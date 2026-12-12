/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import Mathlib.Data.Finset.Card

/-!
# Gallai partitions of complete graphs

A coloring without a rainbow triangle factors into monochromatically joined blocks with
at most two colors between them. We use one representative per block. The induction either
contracts a proper homogeneous set or shows that the entire coloring has at most two colors.
-/

namespace SimpleGraph.EdgeLabeling

open Finset Relation

variable {V K : Type*}

private def triangle (c : V → V → K) (S : Finset V) := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
  c x y = c y z ∨ c y z = c z x ∨ c z x = c x y

private def homogeneous (c : V → V → K) (S M : Finset V) :=
  ∀ y ∈ S, y ∉ M → ∀ x ∈ M, ∀ z ∈ M, c x y = c z y

private def splitting (c : V → V → K) (S : Finset V) := ∃ (p : V → V) (a b : K),
  (∀ x ∈ S, p x ∈ S ∧ p (p x) = p x) ∧ (∃ x ∈ S, ∃ y ∈ S, p x ≠ p y) ∧
  ∀ x ∈ S, ∀ y ∈ S, p x ≠ p y → c x y = c (p x) (p y) ∧ (c x y = a ∨ c x y = b)

private abbrev used (c : V → V → K) (S : Finset V) (k : K) := ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ c x y = k

-- A nontrivial monochromatic component is homogeneous. Thus, when no proper homogeneous
-- set has two vertices, every used color crosses every nontrivial cut.
private lemma crosses {c : V → V → K} (sym : ∀ x y, c x y = c y x) {S : Finset V}
    (tri : triangle c S) (prime : ∀ M ⊆ S, 2 ≤ M.card → homogeneous c S M → M = S)
    {k : K} (hk : used c S k) (B : Finset V) (inside : B.Nonempty) (sub : B ⊆ S)
    (outside : ∃ z ∈ S, z ∉ B) : ∃ x ∈ B, ∃ y ∈ S, y ∉ B ∧ c x y = k := by
  classical
  obtain ⟨a, ha, b, hb, ne, ab⟩ := hk
  let R (x y : V) := x ∈ S ∧ y ∈ S ∧ c x y = k
  let M := S.filter (ReflTransGen R a)
  have ma : a ∈ M := mem_filter.mpr ⟨ha, .refl⟩
  have mb : b ∈ M := mem_filter.mpr ⟨hb, .single ⟨ha, hb, ab⟩⟩
  have size : 2 ≤ M.card := one_lt_card_iff.mpr ⟨a, b, ma, mb, ne⟩
  have all : M = S := by
    apply prime M (filter_subset ..) size; intro y hy out
    have miss {x} (hx : x ∈ S) (path : ReflTransGen R a x) : c x y ≠ k := by
      intro hit; exact out (mem_filter.mpr ⟨hy, path.tail (show R x y from ⟨hx, hy, hit⟩)⟩)
    have val {x} (path : ReflTransGen R a x) : c x y = c a y := by
      induction path with
      | refl => rfl
      | @tail u v p h ih =>
        obtain ⟨hu, hv, col⟩ := h
        have t := tri u hu v hv y hy
        rw [sym y u, col] at t
        have m₁ := miss hu p; have m₂ := miss hv (p.tail ⟨hu, hv, col⟩)
        exact (t.resolve_left (Ne.symm m₂) |>.resolve_right m₁).trans ih
    intro x hx z hz; exact (val (mem_filter.mp hx).2).trans (val (mem_filter.mp hz).2).symm
  by_contra! no
  have side {x} (p : ReflTransGen R a x) : x ∈ B ↔ a ∈ B := by
    induction p with
    | refl => rfl
    | @tail u v _ h ih =>
      obtain ⟨hu, hv, col⟩ := h; apply Iff.trans _ ih; constructor
      · intro vb; by_contra ub; exact no v vb u hu ub ((sym v u).trans col)
      · intro ub; by_contra vb; exact no u ub v hv vb col
  obtain ⟨i, hi⟩ := inside; obtain ⟨o, ho, notin⟩ := outside
  have mi : i ∈ M := all ▸ sub hi; have mo : o ∈ M := all ▸ ho
  exact notin ((side (mem_filter.mp mo).2).mpr ((side (mem_filter.mp mi).2).mp hi))

private lemma split_on {c : V → V → K} (sym : ∀ x y, c x y = c y x) (S : Finset V)
    (tri : triangle c S) (size : 2 ≤ S.card) : splitting c S := by
  classical
  obtain ⟨v, w, hv, hw, vw⟩ := one_lt_card_iff.mp size
  -- A homogeneous block may be contracted to any one of its vertices, then expanded again.
  by_cases modl : ∃ M ⊆ S, 2 ≤ M.card ∧ homogeneous c S M ∧ M ≠ S
  · obtain ⟨M, ms, mc, homog, proper⟩ := modl
    obtain ⟨u, z, mu, mz, uz⟩ := one_lt_card_iff.mp mc
    let q (x : V) := if x ∈ M then u else x
    let T := insert u (S \ M)
    have ts : T ⊆ S := insert_subset (ms mu) sdiff_subset
    have proj (x) (hx : x ∈ S) : q x ∈ T := by by_cases h : x ∈ M <;> simp [q, T, h, hx]
    have fix {x} (hx : x ∈ T) : q x = x := by
      rcases mem_insert.mp hx with rfl | other
      · simp [q]
      · simp [q, (mem_sdiff.mp other).2]
    obtain ⟨y, sy, my⟩ := Finset.not_subset.mp (show ¬S ⊆ M from fun h => proper (ms.antisymm h))
    have two : 2 ≤ T.card := one_lt_card_iff.mpr ⟨u, y, by simp [T], by simp [T, sy, my],
      fun eq => my (eq ▸ mu)⟩
    have less : T.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ts, fun eq => by
      have hz : z ∈ T := eq ▸ ms mz; simp [T, uz.symm, mz] at hz⟩)
    obtain ⟨p, a, b, rep, ⟨i, hi, j, hj, ij⟩, between⟩ := split_on sym T
      (fun x hx y hy z hz => tri x (ts hx) y (ts hy) z (ts hz)) two
    refine ⟨p ∘ q, a, b, ?_, ⟨i, ts hi, j, ts hj, by simpa [fix hi, fix hj] using ij⟩, ?_⟩
    · intro x hx; obtain ⟨t, r⟩ := rep _ (proj x hx); exact ⟨ts t, by simpa [fix t] using r⟩
    · intro x hx y hy diff
      have neq : q x ≠ q y := fun eq => diff (congrArg p eq)
      have color : c x y = c (q x) (q y) := by
        by_cases mx : x ∈ M <;> by_cases my : y ∈ M
        · exact False.elim (neq (by simp [q, mx, my]))
        · simpa [q, mx, my] using homog y hy my x mx u mu
        · simpa [q, mx, my] using (sym x y).trans ((homog x hx mx y my u mu).trans (sym u x))
        · simp [q, mx, my]
      obtain ⟨eq, pal⟩ := between _ (proj x hx) _ (proj y hy) diff
      exact ⟨color.trans eq, color ▸ pal⟩
  have prime (M) (ms : M ⊆ S) (two : 2 ≤ M.card) (hom : homogeneous c S M) : M = S := by
    by_contra ne; exact modl ⟨M, ms, two, hom, ne⟩
  have identity {a b : K} (all : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = a ∨ c x y = b) : splitting c S :=
    ⟨id, a, b, fun _ h => ⟨h, rfl⟩, ⟨v, hv, w, hw, vw⟩, fun x hx y hy ne => ⟨rfl, all x hx y hy ne⟩⟩
  by_cases pair : S.card = 2
  · obtain ⟨a, b, ab, eq⟩ := card_eq_two.mp pair
    apply identity (a := c a b) (b := c b a); intro x hx y hy ne
    rw [eq] at hx hy; simp only [mem_insert, mem_singleton] at hx hy; grind
  let D := S.erase v
  have dc : D.card + 1 = S.card := card_erase_add_one hv
  have less : D.card < S.card := by omega
  have ds : D ⊆ S := erase_subset ..
  have two : 2 ≤ D.card := by omega
  obtain ⟨p, a, b, rep, ⟨i, hi, j, hj, ij⟩, between⟩ := split_on sym D
    (fun x hx y hy z hz => tri x (ds hx) y (ds hy) z (ds hz)) two
  by_cases known : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = a ∨ c x y = b
  · exact identity known
  push Not at known; obtain ⟨x, hx, y, hy, xy, ka, kb⟩ := known
  let k := c x y
  have usedK : used c S k := ⟨x, hx, y, hy, xy, rfl⟩
  -- Each block in D must see the third color k at v: k crosses its cut but cannot
  -- run between blocks of D. This forces all other colors at v to agree.
  have touches (u) (hu : u ∈ D) : ∃ z ∈ D, p z = p u ∧ c v z = k := by
    let B := D.filter fun z => p z = p u
    have bv : v ∉ B := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
    obtain ⟨z, hz, w, sw, out, col⟩ := crosses sym tri prime usedK B
      ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩ ((filter_subset ..).trans ds) ⟨v, hv, bv⟩
    obtain ⟨zd, zp⟩ := mem_filter.mp hz
    have eq : w = v := by
      by_contra ne; have wd : w ∈ D := mem_erase.mpr ⟨ne, sw⟩
      have sep : p z ≠ p w := fun h => out (mem_filter.mpr ⟨wd, h.symm.trans zp⟩)
      have pal := (between z zd w wd sep).2; rw [col] at pal; exact pal.elim ka kb
    subst w; exact ⟨z, zd, zp, (sym ..).trans col⟩
  have forces (u z) (hu : u ∈ D) (hz : z ∈ D) (other : c v u ≠ k) (sep : p u ≠ p z) :
      c v u = c u z := by
    obtain ⟨w, hd, same, kw⟩ := touches z hz
    obtain ⟨uw, pal⟩ := between u hu w hd (same ▸ sep)
    have eq : c u w = c u z := uw.trans (same ▸ (between u hu z hz sep).1.symm)
    have no : c u w ≠ k := fun h =>
      pal.elim (fun ha => ka (h.symm.trans ha)) (fun hb => kb (h.symm.trans hb))
    have t := tri v hv u (ds hu) w (ds hd); rw [sym w v, kw] at t
    exact (t.resolve_right (fun h => h.elim no (Ne.symm other))).trans eq
  have agree {u z} (hu : u ∈ D) (hz : z ∈ D) (uk : c v u ≠ k) (zk : c v z ≠ k) : c v u = c v z := by
    by_cases sep : p u = p z
    · obtain ⟨w, wd, away⟩ : ∃ w ∈ D, p u ≠ p w := by
        by_cases eq : p u = p i
        · exact ⟨j, hj, eq ▸ ij⟩
        · exact ⟨i, hi, eq⟩
      have eq := (between u hu w wd away).1
      rw [forces u w hu wd uk away, forces z w hz wd zk (sep ▸ away), eq,
        (between z hz w wd (sep ▸ away)).1, sep]
    · exact (forces u z hu hz uk sep).trans
        ((sym ..).trans (forces z u hz hu zk (Ne.symm sep)).symm)
  have star (l) (usedL : used c S l) : ∃ z ∈ D, c v z = l := by
    obtain ⟨z, hz, t, ht, out, col⟩ := crosses sym tri prime usedL {v} (singleton_nonempty _)
      (singleton_subset_iff.mpr hv) ⟨w, hw, by simp [vw.symm]⟩
    obtain rfl := mem_singleton.mp hz; exact ⟨t, mem_erase.mpr ⟨by simpa using out, ht⟩, col⟩
  by_cases extra : ∃ z ∈ D, c v z ≠ k
  · obtain ⟨z, hz, zk⟩ := extra; apply identity (a := k) (b := c v z)
    intro u hu t ht ne; obtain ⟨w, wd, eq⟩ := star _ ⟨u, hu, t, ht, ne, rfl⟩
    by_cases hit : c v w = k
    · exact .inl (eq.symm.trans hit)
    · exact .inr (eq.symm.trans (agree wd hz hit zk))
  · apply identity (a := k) (b := k); intro u hu t ht ne
    obtain ⟨w, wd, eq⟩ := star _ ⟨u, hu, t, ht, ne, rfl⟩
    exact .inl (eq.symm.trans (by by_contra miss; exact extra ⟨w, wd, miss⟩))
termination_by S.card

/-- **Complete-graph labeling without a rainbow triangle.** Among the three edge labels of
any three distinct vertices, at least two agree. Such an edge coloring is a Gallai coloring.

Source: X. Li, H. Broersma and L. Wang, *Extremal problems and results related to
Gallai-colorings*, [§1, p. 1](https://arxiv.org/pdf/2006.04879v2#page=1). -/
@[expose] public def NoRainbowTriangle (C : TopEdgeLabeling V K) : Prop :=
  ∀ x y z (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x), C.get x y xy = C.get y z yz ∨
    C.get y z yz = C.get z x zx ∨ C.get z x zx = C.get x y xy

/-- **Gallai partition on a vertex set.** The vertices in $S$ are partitioned into at least
two nonempty blocks. All edges joining the same pair of blocks have one label, and at most
two labels occur between blocks in total. A representative map $p$ fixes its image in $S$;
its fibers on $S$ are precisely the blocks.

Source: X. Li, H. Broersma and L. Wang, *Extremal problems and results related to
Gallai-colorings*, [§2, Theorem 2.1 and following paragraph, p. 4](https://arxiv.org/pdf/2006.04879v2#page=4),
for the conditions on the blocks. -/
@[expose] public def HasGallaiPartitionOn (C : TopEdgeLabeling V K) (S : Finset V) : Prop :=
  ∃ (p : V → V) (a b : K), (∀ x ∈ S, p x ∈ S ∧ p (p x) = p x) ∧
    (∃ x ∈ S, ∃ y ∈ S, p x ≠ p y) ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ h : p x ≠ p y,
      let e := C.get x y (show x ≠ y from fun eq => h (congrArg p eq))
      e = C.get (p x) (p y) h ∧ (e = a ∨ e = b)

open Classical in
private noncomputable def total (C : TopEdgeLabeling V K) (k : K) (x y : V) :=
  if h : x ≠ y then C.get x y h else k

private lemma off {C : TopEdgeLabeling V K} {k : K} {x y : V} (ne : x ≠ y) :
    total C k x y = C.get x y ne := dite_eq_left ne

private lemma sym_total (C : TopEdgeLabeling V K) (k : K) (x y : V) :
    total C k x y = total C k y x := by
  by_cases eq : x = y
  · rw [eq]
  · rw [off eq, off (Ne.symm eq)]; exact get_comm y x _

private lemma tri_of {C : TopEdgeLabeling V K} (safe : C.NoRainbowTriangle) (k : K) (S : Finset V) :
    triangle (total C k) S := by
  intro x _ y _ z _; by_cases xy : x = y
  · subst y; exact .inr (.inl (sym_total C k x z))
  by_cases yz : y = z
  · subst z; exact .inr (.inr (sym_total C k y x))
  by_cases zx : z = x
  · subst z; exact .inl (sym_total C k x y)
  rw [off xy, off yz, off zx]; exact safe x y z xy yz zx

private lemma split_iff (C : TopEdgeLabeling V K) (k : K) (S : Finset V) :
    splitting (total C k) S ↔ C.HasGallaiPartitionOn S := by
  constructor <;> rintro ⟨p, a, b, rep, many, cross⟩ <;> refine ⟨p, a, b, rep, many, ?_⟩ <;>
    intro x hx y hy h <;> have ne : x ≠ y := fun eq => h (congrArg p eq)
  · simpa only [off ne, off h] using cross x hx y hy h
  · simpa only [off ne, off h] using cross x hx y hy h

/-- **Gallai's rainbow-triangle partition theorem.** In a complete graph without a rainbow
triangle, each finite set of at least two vertices has a nontrivial partition. Each pair
of distinct parts is joined monochromatically and at most two colors appear between parts.

Source: T. Gallai (1967), as stated by X. Li, H. Broersma and L. Wang in
[Theorem 2.1, p. 4](https://arxiv.org/pdf/2006.04879v2#page=4), citing Gallai and Gyárfás–Simonyi.
The statement applies to the complete graph on the selected vertices. -/
public theorem NoRainbowTriangle.gallai_partition {C : TopEdgeLabeling V K}
    (safe : C.NoRainbowTriangle) (S : Finset V) (size : 2 ≤ S.card) : C.HasGallaiPartitionOn S := by
  obtain ⟨x, y, _, _, ne⟩ := one_lt_card_iff.mp size
  let k := C.get x y ne
  exact (split_iff C k S).mp (split_on (sym_total C k) S (tri_of safe k S) size)

private lemma tri_from_split {c : V → V → K} (sym : ∀ x y, c x y = c y x) [DecidableEq V]
    {x y z : V} (h : splitting c {x, y, z}) : c x y = c y z ∨ c y z = c z x ∨ c z x = c x y := by
  obtain ⟨p, a, b, _, ⟨u, hu, v, hv, ne⟩, cross⟩ := h
  have hx : x ∈ ({x, y, z} : Finset V) := by simp
  have hy : y ∈ ({x, y, z} : Finset V) := by simp
  have hz : z ∈ ({x, y, z} : Finset V) := by simp
  have notall : ¬(p x = p y ∧ p y = p z) := by
    intro eq; simp only [mem_insert, mem_singleton] at hu hv; grind
  by_cases xy : p x = p y
  · have yz : p y ≠ p z := fun h => notall ⟨xy, h⟩
    have xz : p x ≠ p z := xy ▸ yz
    exact .inr (.inl (by rw [(cross _ hy _ hz yz).1, sym z x, (cross _ hx _ hz xz).1, xy]))
  by_cases yz : p y = p z
  · have xz : p x ≠ p z := yz ▸ xy
    exact .inr (.inr (by rw [sym z x, (cross _ hx _ hz xz).1, (cross _ hx _ hy xy).1, yz]))
  by_cases zx : p z = p x
  · exact .inl (by rw [sym x y, (cross _ hy _ hx (Ne.symm xy)).1, (cross _ hy _ hz yz).1, zx])
  have := (cross _ hx _ hy xy).2; have := (cross _ hy _ hz yz).2; have := (cross _ hz _ hx zx).2
  grind

/-- **Hereditary partition characterization of Gallai colorings.** A complete-graph edge
labeling has no rainbow triangle exactly when its restriction to every finite set of at
least two vertices admits a Gallai partition.

Sources:
- X. Li, H. Broersma and L. Wang, [Theorem 2.1, p. 4](https://arxiv.org/pdf/2006.04879v2#page=4),
  for the forward implication.
- A. Gyárfás and G. Simonyi, [Theorem A and the preceding paragraph, p. 212](https://www.math.u-szeged.hu/~hajnal/seminars/kombszem/cikkek/szemi_gallai_color.pdf#page=2),
  give the recursive description. The equivalence for all finite restrictions is deduced here. -/
public theorem noRainbowTriangle_iff_partitions (C : TopEdgeLabeling V K) : C.NoRainbowTriangle ↔
    ∀ S : Finset V, 2 ≤ S.card → C.HasGallaiPartitionOn S := by
  classical
  refine ⟨fun safe => safe.gallai_partition, ?_⟩; intro all x y z xy yz zx
  let k := C.get x y xy
  have size : 2 ≤ ({x, y, z} : Finset V).card := one_lt_card_iff.mpr ⟨x, y, by simp, by simp, xy⟩
  have tri := tri_from_split (sym_total C k) ((split_iff C k _).mpr (all _ size))
  simpa only [off xy, off yz, off zx] using tri

private lemma adj_color (C : TopEdgeLabeling V K) (k : K) {x y : V} (ne : x ≠ y) :
    (C.labelGraph k).Adj x y ↔ C.get x y ne = k := by simp [ne]

/-- **Spanning colors of a Gallai coloring.** For a finite complete graph with at least two
vertices and no rainbow triangle, some color contains a spanning tree. At most two colors
can contain spanning trees, even if many colors occur on edges.

Sources:
- A. Gyárfás and G. Simonyi, *Edge Colorings of Complete Graphs Without Tricolored Triangles*,
  [p. 212](https://www.math.u-szeged.hu/~hajnal/seminars/kombszem/cikkek/szemi_gallai_color.pdf#page=2), attribute existence to Bialostocki, Dierker and Voxman.
  Their [Theorem 2.2, p. 214](https://www.math.u-szeged.hu/~hajnal/seminars/kombszem/cikkek/szemi_gallai_color.pdf#page=4) gives a stronger spanning-tree result.
- T. Gallai (1967), as stated by Li, Broersma and Wang in
  [Theorem 2.1, p. 4](https://arxiv.org/pdf/2006.04879v2#page=4), gives the partition. The upper bound of two
  spanning colors is deduced here from that result. -/
public theorem NoRainbowTriangle.spanning_colors [Finite V] [Nontrivial V] {C : TopEdgeLabeling V K}
    (safe : C.NoRainbowTriangle) : (∃ k : K, ∃ T : SimpleGraph V, T ≤ C.labelGraph k ∧ T.IsTree) ∧
      ∃ a b : K, ∀ k, (C.labelGraph k).Connected → k = a ∨ k = b := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨p, a, b, rep, ⟨x, _, y, _, xy⟩, cross⟩ := safe.gallai_partition univ
    (by rw [card_univ]; exact Fintype.one_lt_card)
  have fix (z) : p (p z) = p z := (rep z (mem_univ _)).2
  let R := Set.range p
  let r (u : V) : R := ⟨p u, u, rfl⟩
  have distinct : r x ≠ r y := fun h => xy (congrArg Subtype.val h)
  let : Nontrivial R := ⟨⟨_, _, distinct⟩⟩
  have fixed (u : R) : p u.val = u.val := by obtain ⟨v, eq⟩ := u.property; rw [← eq, fix]
  let A := (C.labelGraph a).induce R
  let B := (C.labelGraph b).induce R
  have comp : Aᶜ ≤ B := by
    intro i j h; obtain ⟨ne, no⟩ := h
    have sep : p i.val ≠ p j.val := by rw [fixed, fixed]; exact fun eq => ne (Subtype.ext eq)
    have val : i.val ≠ j.val := fun eq => ne (Subtype.ext eq)
    exact (adj_color C b val).mpr (((cross _ (mem_univ _) _ (mem_univ _) sep).2).resolve_left
      (fun eq => no ((adj_color C a val).mpr eq)))
  have lifted (k) (conn : ((C.labelGraph k).induce R).Connected) : (C.labelGraph k).Connected := by
    have attach (u : V) : (C.labelGraph k).Reachable u (p u) := by
      obtain ⟨w, hw⟩ := conn.preconnected.exists_adj_of_nontrivial (r u)
      have edge : (C.labelGraph k).Adj (p u) w.val := hw
      have sep : p u ≠ p w.val := by rw [fixed]; exact edge.ne
      have eq := (cross u (mem_univ _) w.val (mem_univ _) sep).1
      have same : C.get (p u) (p w.val) sep = k :=
        (adj_color C k sep).mp (by simpa [fixed w] using edge)
      have first := (adj_color C k (fun h => sep (congrArg p h))).mpr (eq.trans same)
      exact first.reachable.trans edge.symm.reachable
    refine ⟨fun u v => ((attach u).trans (?_ : (C.labelGraph k).Reachable (p u) (p v))).trans
      (attach v).symm⟩
    exact (conn.preconnected (r u) (r v)).map (Embedding.induce R).toHom
  constructor
  · obtain ca | cb := A.connected_or_connected_compl
    · exact ⟨a, (lifted a ca).exists_isTree_le⟩
    · exact ⟨b, (lifted b (cb.mono comp)).exists_isTree_le⟩
  · refine ⟨a, b, fun k conn => ?_⟩
    obtain ⟨u, hu, v, hv, edge⟩ := conn.preconnected.exists_adj_of_mem_of_notMem
      (s := {u | p u = p x}) (u := x) (v := y) rfl (Ne.symm xy)
    have sep : p u ≠ p v := fun eq => hv (eq.symm.trans hu)
    have pal := (cross u (mem_univ _) v (mem_univ _) sep).2
    rwa [(adj_color C k edge.ne).mp edge] at pal

private def palette [DecidableEq K] (c : V → V → K) (S : Finset V) : Finset K :=
  S.offDiag.image fun e => c e.1 e.2

private lemma mem_palette [DecidableEq K] {c : V → V → K} {S : Finset V} {k : K} :
    k ∈ palette c S ↔ used c S k := by
  constructor
  · intro h; obtain ⟨⟨x, y⟩, he, rfl⟩ := mem_image.mp h
    obtain ⟨hx, hy, ne⟩ := mem_offDiag.mp he; exact ⟨x, hx, y, hy, ne, rfl⟩
  · rintro ⟨x, hx, y, hy, ne, rfl⟩; exact mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, ne⟩, rfl⟩

private lemma palette_bound [DecidableEq K] {c : V → V → K} (sym : ∀ x y, c x y = c y x)
    (S : Finset V) (tri : triangle c S) : (palette c S).card ≤ S.card - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [palette]
  | @insert x D miss ih =>
    have sub := subset_insert x D
    have hD := ih (fun u hu v hv w hw => tri u (sub hu) v (sub hv) w (sub hw))
    rcases D.eq_empty_or_nonempty with rfl | non
    · simp [palette]
    have split : ∀ k ∈ palette c (insert x D), k ∈ palette c D ∨ ∃ y ∈ D, c x y = k := by
      intro k hk; obtain ⟨u, hu, v, hv, ne, eq⟩ := mem_palette.mp hk
      simp only [mem_insert] at hu hv
      rcases hu with ru | hu <;> rcases hv with rv | hv
      · exact False.elim (ne (ru.trans rv.symm))
      · exact .inr ⟨v, hv, ru ▸ eq⟩
      · exact .inr ⟨u, hu, (sym ..).trans (rv ▸ eq)⟩
      · exact .inl (mem_palette.mpr ⟨u, hu, v, hv, ne, eq⟩)
    rw [card_insert_of_notMem miss, Nat.add_sub_cancel]
    by_cases new : ∃ u ∈ D, c x u ∉ palette c D
    · obtain ⟨u, hu, fresh⟩ := new
      have one : palette c (insert x D) ⊆ insert (c x u) (palette c D) := by
        intro k hk; obtain old | ⟨v, hv, eq⟩ := split k hk
        · exact mem_insert_of_mem old
        · by_cases seen : k ∈ palette c D
          · exact mem_insert_of_mem seen
          · apply mem_insert.mpr; left; by_cases uv : u = v
            · simpa [uv] using eq.symm
            have prior := mem_palette.mpr (show used c D (c u v) from ⟨u, hu, v, hv, uv, rfl⟩)
            have t := tri x (mem_insert_self ..) u (sub hu) v (sub hv); rw [sym v x, eq] at t
            exact (t.resolve_left (fun h => fresh (h ▸ prior))).resolve_left
              (fun h => seen (h ▸ prior))
      have h := card_le_card one; rw [card_insert_of_notMem fresh] at h
      have := card_pos.mpr non; omega
    · push Not at new
      have bound : palette c (insert x D) ⊆ palette c D := by
        intro k hk; obtain old | ⟨v, hv, rfl⟩ := split k hk
        · exact old
        · exact new v hv
      exact (card_le_card bound).trans (hD.trans (Nat.sub_le ..))

private lemma range_palette [Fintype V] [DecidableEq K] (C : TopEdgeLabeling V K) (k : K) :
    Set.range C = (palette (total C k) univ : Set K) := by
  ext l; constructor
  · rintro ⟨⟨⟨x, y⟩, h⟩, rfl⟩; exact mem_palette.mpr ⟨x, mem_univ _, y, mem_univ _, h, off h⟩
  · intro h; obtain ⟨x, _, y, _, ne, eq⟩ := mem_palette.mp h
    exact ⟨⟨s(x, y), ne⟩, (off ne).symm.trans eq⟩

/-- **Color bound without a rainbow triangle.** A complete graph on $n$ vertices
whose edge-labeling has no rainbow triangle uses at most $n-1$ colors, with the upper bound
read as zero when $n=0$. The count is of colors that actually occur.

Source: R. M. Adin et al., *Transitive and Gallai colorings*, [Corollary 3.1, p. 13](https://arxiv.org/pdf/2309.11203v1#page=13),
attributing the maximum $n-1$ at positive orders to Erdős, Simonovits and Sós. The zero-order
case is not stated there and is proved here. -/
public theorem NoRainbowTriangle.ncard_range_le [Fintype V] {C : TopEdgeLabeling V K}
    (safe : C.NoRainbowTriangle) : (Set.range C).ncard ≤ Fintype.card V - 1 := by
  classical
  cases isEmpty_or_nonempty K with
  | inl empty => simp [Set.eq_empty_of_isEmpty (Set.range C)]
  | inr existsK =>
    let k := Classical.arbitrary K
    rw [range_palette C k, Set.ncard_coe_finset, ← card_univ (α := V)]
    exact palette_bound (sym_total C k) univ (tri_of safe k univ)

/-- **A Gallai coloring attaining the anti-Ramsey bound.** For every $n\ge0$ the complete
graph on $n+1$ ordered vertices admits a rainbow-triangle-free labeling using exactly $n$
colors.

Sources:
- P. Erdős, M. Simonovits and V. T. Sós, as stated in Adin et al., *Transitive and Gallai
  colorings*, [Corollary 3.1, p. 13](https://arxiv.org/pdf/2309.11203v1#page=13), for the sharp bound.
- A. Gyárfás and G. Simonyi, *Edge Colorings of Complete Graphs Without Tricolored Triangles*,
  [p. 212](https://www.math.u-szeged.hu/~hajnal/seminars/kombszem/cikkek/szemi_gallai_color.pdf#page=2), describe the extremal coloring by stars. -/
public theorem exists_noRainbowTriangle_ncard_range (n : ℕ) :
    ∃ C : TopEdgeLabeling (Fin (n + 1)) (Fin (n + 1)),
      C.NoRainbowTriangle ∧ (Set.range C).ncard = n := by
  let C : TopEdgeLabeling (Fin (n + 1)) (Fin (n + 1)) := EdgeLabeling.mk (fun x y _ => min x y)
    (fun x y _ => min_comm y x)
  refine ⟨C, ?_, ?_⟩
  · intro x y z xy yz zx; change min x y = min y z ∨ min y z = min z x ∨ min z x = min x y
    grind
  · have exactRange : Set.range C = ((univ : Finset (Fin (n + 1))).erase (Fin.last n) : Set _) := by
      ext i; constructor
      · rintro ⟨⟨⟨x, y⟩, ne⟩, rfl⟩
        change min x y ∈ (univ : Finset _).erase _; apply mem_erase.mpr; refine ⟨?_, mem_univ _⟩
        change x ≠ y at ne; intro eq
        have h₁ := (min_le_left x y); have h₂ := (min_le_right x y); rw [eq] at h₁ h₂
        exact ne ((le_antisymm (Fin.le_last x) h₁).trans (le_antisymm (Fin.le_last y) h₂).symm)
      · intro mem; have ne := (mem_erase.mp mem).1
        refine ⟨⟨s(i, Fin.last n), ne⟩, ?_⟩; exact min_eq_left (Fin.le_last i)
    rw [exactRange, Set.ncard_coe_finset, card_erase_of_mem (mem_univ _)]; simp

end SimpleGraph.EdgeLabeling
