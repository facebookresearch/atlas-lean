/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.HeilmannLieb
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.Fintype.List
import Mathlib.Tactic.Ring

/-!
# Godsil's rooted path tree

A vertex is an actual repetition-free vertex list starting at the root. An edge adds or
removes its final vertex. All polynomial identities below are over the integers.

The proof applies the base graph’s matching-polynomial deletion recurrence and factors
products over disjoint branches of the tree. In the divisibility step the graph left
by deleting the base root need not be connected: each of its components contributes
one factor from a distinct branch. The final conversion to characteristic polynomials
uses the matching-polynomial theorem for forests. `evalPair` evaluates both tree
polynomials at any integer without division, including at common zeros.
-/
namespace SimpleGraph.GodsilPathTree
open Finset Polynomial Function
variable {V W : Type*} [Fintype V] [Fintype W]

private def matchingMap {k : ℕ} {A B : Type*} {K : SimpleGraph A} {L : SimpleGraph B} (f : K ≃g L)
        (M : {M : K.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k}) :
        {N : L.Subgraph // N.IsMatching ∧ N.edgeSet.ncard = k} :=
      ⟨M.val.map f.toHom, M.prop.1.map f.toHom f.injective, by
        rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _
          (Sym2.map.injective (show Injective f.toHom from f.injective))]
        exact M.prop.2⟩

private lemma matching_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.matchingPolynomial = H.matchingPolynomial := by
  classical
  have card (k : ℕ) : Nat.card {M : G.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k} =
      Nat.card {M : H.Subgraph // M.IsMatching ∧ M.edgeSet.ncard = k} := by
    exact Nat.card_congr {
      toFun := matchingMap e, invFun := matchingMap e.symm
      left_inv := fun M => Subtype.ext (by simp [matchingMap, ← Subgraph.map_comp])
      right_inv := fun M => Subtype.ext (by simp [matchingMap, ← Subgraph.map_comp]) }
  simp only [matchingPolynomial, Fintype.card_congr e.toEquiv, card]

private noncomputable def poly (G : SimpleGraph V) (s : Finset V) : ℤ[X] :=
  (G.induce (s : Set V)).matchingPolynomial
omit [Fintype V] in
private lemma poly_nonzero (G : SimpleGraph V) (s : Finset V) : poly G s ≠ 0 :=
  (matchingPolynomial_monic _).ne_zero
omit [Fintype V] in
private lemma poly_empty (G : SimpleGraph V) : poly G ∅ = 1 := by
  classical
  have hc : Fintype.card ↥((∅ : Finset V) : Set V) = 0 := by simp
  rw [poly, matchingPolynomial, hc, show 0 / 2 + 1 = 1 by decide, sum_range_one,
    card_isMatching_ncard_edgeSet_zero]; simp
private lemma poly_full (G : SimpleGraph V) : poly G univ = G.matchingPolynomial := by
  classical
  unfold poly; apply matching_iso
  exact { toEquiv := { toFun := Subtype.val, invFun := fun v => ⟨v, mem_univ _⟩
                       left_inv := fun _ => rfl, right_inv := fun _ => rfl }
          map_rel_iff' := Iff.rfl }

omit [Fintype V] in
private lemma del [Finite V] (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    {s : Finset V} {x : V} (h : x ∈ s) :
    poly G s = X * poly G (s.erase x) - ∑ y ∈ s.filter (G.Adj x), poly G ((s.erase x).erase y) :=
  matchingPolynomial_induce_erase G h

-- Factorization on separated vertex sets, deduced from the library deletion recurrence.
omit [Fintype V] in
private lemma split_poly [Finite V] (G : SimpleGraph V) [DecidableEq V] (a b : Finset V)
    (dis : Disjoint a b) (sep : ∀ x ∈ a, ∀ y ∈ b, ¬G.Adj x y) :
    poly G (a ∪ b) = poly G a * poly G b := by
  classical
  induction a using Finset.strongInductionOn with
  | _ a ih =>
    rcases a.eq_empty_or_nonempty with rfl | ⟨x, hx⟩; · simp [poly_empty]
    have nb : x ∉ b := fun h => Finset.disjoint_left.mp dis hx h
    have one : (a ∪ b).erase x = a.erase x ∪ b := by
      ext; simp only [mem_erase, mem_union]; grind only
    have arg : (a ∪ b).filter (G.Adj x) = a.filter (G.Adj x) := by
      ext y; simp; grind only [sep x hx y]
    have sub {s : Finset V} (hs : s ⊂ a) : poly G (s ∪ b) = poly G s * poly G b :=
      ih s hs (dis.mono_left hs.subset) (fun u m => sep u (hs.subset m))
    rw [del G (mem_union_left b hx), del G hx, one, arg, sub (erase_ssubset hx)]
    have each (y) (m : y ∈ a.filter (G.Adj x)) : poly G ((a.erase x ∪ b).erase y) =
        poly G ((a.erase x).erase y) * poly G b := by
      have ym := (mem_filter.mp m).1; have ny : y ∉ b := fun h => Finset.disjoint_left.mp dis ym h
      have eq : (a.erase x ∪ b).erase y = (a.erase x).erase y ∪ b := by
        ext; simp only [mem_erase, mem_union]; grind only
      rw [eq]; apply sub
      exact Finset.ssubset_of_subset_of_ssubset (erase_subset ..) (erase_ssubset hx)
    rw [sum_congr rfl each, ← sum_mul]; ring

/-- **Path-list ambient type.** A list with no repeated vertex. The actual rooted tree
uses only the nonempty lists beginning at its root and following edges of the given graph.

Source: J.-C. Wan, Y. Wang and A. Mohammadian, [*On the location of zeros of the Laplacian matching polynomials of graphs*, §1, p. 3](https://arxiv.org/pdf/2103.10580v2#page=3), rooted paths. -/
public abbrev Word (V : Type*) := {l : List V // l.Nodup}

private def step (p q : Word V) := ∃ v, q.val = p.val ++ [v]
private def frame (V : Type*) : SimpleGraph (Word V) := SimpleGraph.fromRel step
omit [Fintype V] in
private lemma frame_adj {p q : Word V} : (frame V).Adj p q ↔ step p q ∨ step q p := by
  rw [frame, fromRel_adj]; constructor
  · exact And.right
  · intro h; refine ⟨?_, h⟩; rintro rfl
    rcases h with ⟨v, e⟩ | ⟨v, e⟩ <;> have l := congrArg List.length e <;> simp at l

-- A maximum-length vertex on a putative cycle cannot have its two distinct cycle
-- neighbors: a shorter neighbor is uniquely determined by removing the last entry.
omit [Fintype V] in
private lemma frame_acyclic : (frame V).IsAcyclic := by
  classical
  intro x p cycle
  obtain ⟨v, m, maxi⟩ := p.support.toFinset.exists_max_image (fun w => w.val.length)
    ⟨x, List.mem_toFinset.mpr p.start_mem_support⟩
  have bound (w : Word V) (adj : p.toSubgraph.Adj v w) : w.val = v.val.dropLast := by
    have h := maxi w (List.mem_toFinset.mpr (Walk.mem_support_of_adj_toSubgraph adj.symm))
    rcases frame_adj.mp (p.toSubgraph.adj_sub adj) with ⟨a, e⟩ | ⟨a, e⟩
    · rw [e, List.length_append] at h; simp at h
    · rw [e]; simp
  have small : (p.toSubgraph.neighborSet v).Subsingleton := fun w hw t ht =>
    Subtype.ext ((bound w hw).trans (bound t ht).symm)
  let _ : Finite (p.toSubgraph.neighborSet v) := small.finite.to_subtype
  have le := Set.ncard_le_one_iff_subsingleton.mpr small
  rw [cycle.ncard_neighborSet_toSubgraph_eq_two (List.mem_toFinset.mp m)] at le; omega

variable (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]

-- `base` is the already visited prefix, ending at `r`. Allowed continuations must
-- stay in `a`. The ambient no-repetitions proof also excludes all earlier vertices.
private noncomputable def cone (base : Word V) (r : V) (a : Finset V) : Finset (Word V) := by
  classical exact univ.filter fun w => ∃ l : List V, w.val = base.val ++ l ∧
    (r :: l).IsChain G.Adj ∧ ∀ v ∈ l, v ∈ a
omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma mem_cone {base : Word V} {r : V} {a : Finset V} {w : Word V} : w ∈ cone G base r a ↔
    ∃ l : List V, w.val = base.val ++ l ∧ (r :: l).IsChain G.Adj ∧ ∀ v ∈ l, v ∈ a := by
  classical simp [cone]
omit [DecidableEq V] [DecidableRel G.Adj] in
private lemma self_mem (base : Word V) (r : V) (a : Finset V) : base ∈ cone G base r a :=
  (mem_cone G).mpr ⟨[], by simp, by simp, by simp⟩
private def snoc (base : Word V) (u : V) (fresh : u ∉ base.val) : Word V :=
  ⟨base.val ++ [u], by simp [List.nodup_append, base.prop]; grind only⟩
omit [Fintype V] [DecidableEq V] in
private lemma snoc_inj {base : Word V} {u v} {hu hv}
    (h : snoc base u hu = snoc base v hv) : u = v := by
  have e := congrArg Subtype.val h; simpa [snoc] using e

private def nexts (a : Finset V) (r : V) := a.filter (G.Adj r)
private abbrev Kid (a : Finset V) (r : V) := ↥(nexts G a r)
private def child {a : Finset V} {r} {base : Word V}
    (free : ∀ v ∈ a, v ∉ base.val) (i : Kid G a r) :=
  snoc base i.val (free _ (mem_filter.mp i.prop).1)
private noncomputable def branch {a : Finset V} {r} {base : Word V}
    (free : ∀ v ∈ a, v ∉ base.val) (i : Kid G a r) :=
  cone G (child G free i) i.val (a.erase i.val)
omit [Fintype V] in
private lemma child_free {a : Finset V} {r} {base : Word V} (free : ∀ v ∈ a, v ∉ base.val)
    (i : Kid G a r) :
    ∀ v ∈ a.erase i.val, v ∉ (child G free i).val := by
  intro v m; simp only [child, snoc, List.mem_append, List.mem_singleton]
  exact not_or.mpr ⟨free _ (mem_erase.mp m).2, (mem_erase.mp m).1⟩
private lemma branch_sides {a : Finset V} {r} {base : Word V} (free : ∀ v ∈ a, v ∉ base.val)
    (i : Kid G a r) {w : Word V} (m : w ∈ branch G free i) : w ∈ cone G base r a ∧ w ≠ base := by
  obtain ⟨l, eq, chain, inc⟩ := (mem_cone G).mp m
  change w.val = (base.val ++ [i.val]) ++ l at eq
  rw [List.append_assoc, List.singleton_append] at eq
  refine ⟨(mem_cone G).mpr ⟨i.val :: l, eq,
    List.isChain_cons_cons.mpr ⟨(mem_filter.mp i.prop).2, chain⟩, ?_⟩, ?_⟩
  · intro v vm; rcases List.mem_cons.mp vm with rfl | m
    · exact (mem_filter.mp i.prop).1
    · exact mem_of_mem_erase (inc v m)
  · intro e; rw [e] at eq; have h := congrArg List.length eq; simp at h
private lemma branches_cover {a : Finset V} {r} {base : Word V} (free : ∀ v ∈ a, v ∉ base.val) :
    (cone G base r a).erase base = univ.biUnion (branch G (r := r) free) := by
  ext w; simp only [mem_erase, mem_biUnion, mem_univ, true_and]; constructor
  · rintro ⟨ne, m⟩; obtain ⟨l, eq, chain, inc⟩ := (mem_cone G).mp m; cases l with
    | nil => exact (ne (Subtype.ext (by simpa using eq))).elim
    | cons v l =>
      have vm := inc v (by simp)
      let i : Kid G a r := ⟨v, mem_filter.mpr ⟨vm, (List.isChain_cons_cons.mp chain).1⟩⟩
      have nd := w.prop; rw [eq, List.nodup_append] at nd
      refine ⟨i, (mem_cone G).mpr ⟨l, by simpa [child, snoc, i] using eq,
        (List.isChain_cons_cons.mp chain).2, ?_⟩⟩
      intro u um; refine mem_erase.mpr ⟨?_, inc u (by simp [um])⟩
      intro e; exact (List.nodup_cons.mp nd.2.1).1 ((show u = v from e) ▸ um)
  · rintro ⟨i, im⟩; exact ⟨(branch_sides G free i im).2, (branch_sides G free i im).1⟩

private lemma distinct_branch {a : Finset V} {r} {base : Word V} (free : ∀ v ∈ a, v ∉ base.val)
    {i j : Kid G a r} {p q} (pm : p ∈ branch G free i) (qm : q ∈ branch G free j)
    (pref : p.val <+: q.val) : i = j := by
  obtain ⟨s, ep, _, _⟩ := (mem_cone G).mp pm; obtain ⟨t, eq, _, _⟩ := (mem_cone G).mp qm
  obtain ⟨u, ext⟩ := pref; rw [ep, eq] at ext
  simp only [child, snoc, List.append_assoc, List.cons_append,
    List.append_cancel_left_eq, List.cons.injEq] at ext
  exact Subtype.ext ext.1

open Classical in
private lemma neighbors_eq {a : Finset V} {r} {base : Word V} (free : ∀ v ∈ a, v ∉ base.val) :
    (cone G base r a).filter ((frame V).Adj base) = univ.image (child G (r := r) free) := by
  ext w; simp only [mem_filter, mem_image, mem_univ, true_and]; constructor
  · rintro ⟨m, e⟩; obtain ⟨l, eq, c, inc⟩ := (mem_cone G).mp m
    rcases frame_adj.mp e with ⟨v, h⟩ | ⟨v, h⟩
    · have e' : l = [v] := List.append_cancel_left (eq.symm.trans h); subst l
      exact ⟨⟨v, mem_filter.mpr ⟨inc v (by simp), (List.isChain_cons_cons.mp c).1⟩⟩,
        Subtype.ext h.symm⟩
    · have len := congrArg List.length h
      rw [eq, List.length_append, List.length_append] at len; simp at len; omega
  · rintro ⟨i, rfl⟩
    exact ⟨(branch_sides G free i (self_mem ..)).1, frame_adj.mpr (Or.inl ⟨i.val, rfl⟩)⟩

private lemma factor_family {A I : Type*} [Finite A] [DecidableEq A]
    (K : SimpleGraph A) (s : Finset I)
    (B : I → Finset A) (dis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j))
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, ¬K.Adj x y) :
    poly K (s.biUnion B) = ∏ i ∈ s, poly K (B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poly_empty]
  | @insert i s hi ih =>
    rw [biUnion_insert, prod_insert hi, split_poly]
    · congr 1; exact ih (fun j hj k hk => dis j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
        (fun j hj k hk => sep j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    · apply Finset.disjoint_left.mpr; intro x m n; obtain ⟨j, jm, n⟩ := mem_biUnion.mp n
      exact Finset.disjoint_left.mp (dis i (by simp) j (by simp [jm]) (fun e => hi (e ▸ jm))) m n
    · intro x m y n; obtain ⟨j, jm, n⟩ := mem_biUnion.mp n
      exact sep i (by simp) j (by simp [jm]) (fun e => hi (e ▸ jm)) x m y n

private lemma branch_dis {a : Finset V} {r} {base : Word V} (free : ∀ v ∈ a, v ∉ base.val)
    {i j : Kid G a r} (ne : i ≠ j) : Disjoint (branch G free i) (branch G free j) :=
  Finset.disjoint_left.mpr fun _ m n => ne (distinct_branch G free m n ⟨[], by simp⟩)
private lemma branch_sep {a : Finset V} {r} {base : Word V} (free : ∀ v ∈ a, v ∉ base.val)
    {i j : Kid G a r} (ne : i ≠ j) {x y} (m : x ∈ branch G free i)
    (n : y ∈ branch G free j) : ¬(frame V).Adj x y := by
  intro adj; rcases frame_adj.mp adj with ⟨v, h⟩ | ⟨v, h⟩
  · exact ne (distinct_branch G free m n ⟨_, h.symm⟩)
  · exact ne (distinct_branch G free n m ⟨_, h.symm⟩).symm

private lemma branch_factor {a : Finset V} {r : V} {base : Word V} (free : ∀ v ∈ a, v ∉ base.val) :
    poly (frame V) ((cone G base r a).erase base) =
      ∏ i : Kid G a r, poly (frame V) (branch G free i) := by
  rw [branches_cover G free]; apply factor_family <;> intro i _ j _ ne
  · exact branch_dis G free ne
  · intro x m y n; exact branch_sep G free ne m n

private lemma branch_erase_poly {a : Finset V} {r} {base : Word V}
    (free : ∀ v ∈ a, v ∉ base.val) (i : Kid G a r) :
    poly (frame V) (((cone G base r a).erase base).erase (child G free i)) =
      poly (frame V) ((branch G free i).erase (child G free i)) *
      ∏ j ∈ univ.erase i, poly (frame V) (branch G free j) := by
  classical
  let B := branch G (r := r) free; let R := (univ.erase i).biUnion B
  have dj : Disjoint (B i) R := by
    apply Finset.disjoint_left.mpr; intro x m n; obtain ⟨j, jm, xm⟩ := mem_biUnion.mp n
    exact Finset.disjoint_left.mp (branch_dis G free (mem_erase.mp jm).1.symm) m xm
  have h : child G free i ∉ R := fun m => Finset.disjoint_left.mp dj (self_mem ..) m
  have eq : ((cone G base r a).erase base).erase (child G free i) =
      (B i).erase (child G free i) ∪ R := by
    rw [branches_cover G free]; conv_lhs => rw [← insert_erase (mem_univ i), biUnion_insert]
    ext; simp only [mem_erase, mem_union]; grind only
  rw [eq, split_poly]
  · congr 1; apply factor_family
    · exact fun j _ k _ ne => branch_dis G free ne
    · exact fun j _ k _ ne x m y n => branch_sep G free ne m n
  · exact dj.mono_left (erase_subset ..)
  · intro x m y n; obtain ⟨j, jm, ym⟩ := mem_biUnion.mp n
    exact branch_sep G free (mem_erase.mp jm).1.symm (mem_of_mem_erase m) ym

private lemma cancel_rest {a : Finset V} {r} {base : Word V}
    (free : ∀ v ∈ a, v ∉ base.val) (i : Kid G a r)
    (h : poly G (a.erase i.val) * poly (frame V) (branch G free i) =
      poly G a * poly (frame V) ((branch G free i).erase (child G free i))) :
    poly G (a.erase i.val) * poly (frame V) ((cone G base r a).erase base) =
      poly G a * poly (frame V) (((cone G base r a).erase base).erase (child G free i)) := by
  classical
  let f (j : Kid G a r) := poly (frame V) (branch G free j)
  have factor : (∏ j, f j) = f i * ∏ j ∈ univ.erase i, f j :=
    (mul_prod_erase univ f (mem_univ i)).symm
  rw [branch_erase_poly G free, branch_factor G free, factor, ← mul_assoc, ← mul_assoc]
  exact congrArg (· * _) h

omit [DecidableRel G.Adj] in
private lemma identity_core (a : Finset V) (r : V) (base : Word V) (rm : r ∈ base.val)
    (free : ∀ v ∈ a, v ∉ base.val) : poly G a * poly (frame V) (cone G base r a) =
      poly G (insert r a) * poly (frame V) ((cone G base r a).erase base) := by
  classical
  induction a using Finset.strongInductionOn generalizing r base with
  | _ a ih =>
    let D := (cone G base r a).erase base
    have each (i : Kid G a r) : poly G (a.erase i.val) * poly (frame V) D =
        poly G a * poly (frame V) (D.erase (child G free i)) := by
      apply cancel_rest G free i; have m := (mem_filter.mp i.prop).1
      have h := ih _ (erase_ssubset m) i.val (child G free i)
        (show i.val ∈ (child G free i).val by simp [child, snoc]) (child_free G free i)
      rw [insert_erase m] at h; exact h
    have nr : r ∉ a := fun m => free _ m rm
    have orig := del G (mem_insert_self r a); rw [erase_insert nr, filter_insert] at orig
    simp only [G.loopless.irrefl r, ite_false] at orig
    have tree := del (frame V) (self_mem G base r a); rw [neighbors_eq G free] at tree
    have inj : Injective (child G (r := r) free) := fun i j eq => Subtype.ext (snoc_inj eq)
    rw [sum_image inj.injOn] at tree
    have origsum : (∑ v ∈ a.filter (G.Adj r), poly G (a.erase v)) =
      ∑ i : Kid G a r, poly G (a.erase i.val) := by
      rw [← sum_attach]; rfl
    rw [origsum] at orig; rw [tree, orig]; change _ * (X * _ - _) = (X * _ - _) * poly (frame V) D
    rw [mul_sub, sub_mul, mul_sum, sum_mul]; congr 1
    · ring
    · exact sum_congr rfl fun i _ => (each i).symm

private abbrev Comp (a : Finset V) := (G.induce (a : Set V)).ConnectedComponent
private noncomputable def block {a : Finset V} (C : Comp G a) : Finset V := by
  classical exact a.filter fun v => ∃ m : v ∈ a, (⟨v, m⟩ : a) ∈ C.supp
omit [Fintype V] in
private lemma in_block {a : Finset V} {C : Comp G a} {v} :
    v ∈ block G C ↔ ∃ m : v ∈ a, (⟨v, m⟩ : a) ∈ C.supp := by
  classical simp only [block, mem_filter]; exact ⟨And.right, fun h => ⟨h.choose, h⟩⟩
omit [Fintype V] in
private lemma block_sub {a : Finset V} (C : Comp G a) : block G C ⊆ a :=
  fun _ m => ((in_block G).mp m).choose
omit [Fintype V] in
private lemma stays {a : Finset V} (C : Comp G a) {u v} (um : u ∈ block G C) (vm : v ∈ a)
    (edge : G.Adj u v) : v ∈ block G C := by
  obtain ⟨hu, m⟩ := (in_block G).mp um; apply (in_block G).mpr; refine ⟨vm, ?_⟩
  exact C.mem_supp_of_adj_mem_supp m (show (G.induce (a : Set V)).Adj ⟨u, hu⟩ ⟨v, vm⟩ from edge)
omit [Fintype V] in
private lemma blocks_dis {a : Finset V} {C D : Comp G a} (ne : C ≠ D) :
    Disjoint (block G C) (block G D) := by
  apply Finset.disjoint_left.mpr; intro x m n
  obtain ⟨h, m⟩ := (in_block G).mp m; obtain ⟨_, n⟩ := (in_block G).mp n
  exact ne (ConnectedComponent.eq_of_common_vertex m n)
omit [Fintype V] in
private lemma blocks_product [Finite V] (a : Finset V) :
    poly G a = ∏ C : Comp G a, poly G (block G C) := by
  classical
  have eq : a = univ.biUnion (block G (a := a)) := by
    ext v; simp only [mem_biUnion, mem_univ, true_and]; constructor
    · intro m; refine ⟨(G.induce (a : Set V)).connectedComponentMk ⟨v, m⟩, ?_⟩
      exact (in_block G).mpr ⟨m, rfl⟩
    · rintro ⟨C, m⟩; exact block_sub G C m
  conv_lhs => rw [eq]
  apply factor_family
  · intro i _ j _ ne; exact blocks_dis G ne
  · intro i _ j _ ne x m y n edge
    exact Finset.disjoint_left.mp (blocks_dis G ne) (stays G i m (block_sub G j n) edge) n
omit [Fintype V] in
private lemma block_pre {a : Finset V} (C : Comp G a) :
    (G.induce (block G C : Set V)).Preconnected := by
  let f : C.toSimpleGraph →g G.induce (block G C : Set V) :=
    ⟨fun v => ⟨v.val.val, (in_block G).mpr ⟨v.val.prop, v.prop⟩⟩, fun e => e⟩
  have onto : Surjective f := by
    rintro ⟨v, m⟩; obtain ⟨h, k⟩ := (in_block G).mp m; exact ⟨⟨⟨v, h⟩, k⟩, rfl⟩
  exact (C.connected_toSimpleGraph.map f onto).preconnected
omit [Fintype V] in
private lemma choose_child {a : Finset V} {r : V} (nr : r ∉ a)
    (pre : (G.induce (↑(insert r a) : Set V)).Preconnected)
    (C : Comp G a) : ∃ i : Kid G a r, i.val ∈ block G C := by
  classical
  obtain ⟨x, xm⟩ := C.nonempty_supp
  let s := insert r a; let v : s := ⟨r, mem_insert_self ..⟩
  let w : s := ⟨x.val, mem_insert_of_mem x.prop⟩
  have mem : w.val ∈ block G C := (in_block G).mpr ⟨x.prop, xm⟩
  obtain ⟨p⟩ := pre v w
  have start : v.val ∉ block G C := fun m => nr (block_sub G C m)
  obtain ⟨d, _, out, inn⟩ := p.exists_boundary_dart {u | u.val ∉ block G C}
    start (by simpa using mem)
  change d.fst.val ∉ block G C at out; have inside : d.snd.val ∈ block G C := by simpa using inn
  have h : d.fst.val = r := by rcases mem_insert.mp d.fst.prop with h | h; · exact h
                               exact (out (stays G C inside h d.adj.symm)).elim
  have edge : G.Adj r d.snd.val := Eq.mp (congrArg (fun t => G.Adj t d.snd.val) h) d.adj
  exact ⟨⟨d.snd.val, mem_filter.mpr ⟨block_sub G C inside, edge⟩⟩, inside⟩

omit [Fintype V] in
private lemma chain_stays {a : Finset V} (C : Comp G a) {u : V} (um : u ∈ block G C) (l : List V)
    (chain : (u :: l).IsChain G.Adj) (within : ∀ v ∈ l, v ∈ a) : ∀ v ∈ l, v ∈ block G C := by
  induction l generalizing u with
  | nil => simp
  | cons j l ih =>
    have jm := stays G C um (within j (by simp)) (List.isChain_cons_cons.mp chain).1
    intro v m; rcases List.mem_cons.mp m with rfl | vm; · exact jm
    exact ih jm (List.isChain_cons_cons.mp chain).2 (fun w m => within w (by simp [m])) v vm

omit [DecidableRel G.Adj] in
private lemma divides_core (a : Finset V) (r : V) (base : Word V) (rm : r ∈ base.val)
    (free : ∀ v ∈ a, v ∉ base.val) (pre : (G.induce (↑(insert r a) : Set V)).Preconnected) :
    poly G (insert r a) ∣ poly (frame V) (cone G base r a) := by
  classical
  induction a using Finset.strongInductionOn generalizing base r with
  | _ a ih =>
    have nr : r ∉ a := fun h => free r h rm
    choose pick picked using choose_child G nr pre
    have inj : Injective pick := by
      intro i j eq; by_contra ne
      exact Finset.disjoint_left.mp (blocks_dis G ne) (picked i) (eq ▸ picked j)
    have divides (C : Comp G a) : poly G (block G C) ∣ poly (frame V) (branch G free (pick C)) := by
      let B := block G C; let j := pick C; have jm : j.val ∈ B := picked C
      have sub : B.erase j.val ⊆ a.erase j.val := erase_subset_erase _ (block_sub G C)
      have sm : B.erase j.val ⊂ a :=
        Finset.ssubset_of_subset_of_ssubset sub (erase_ssubset (block_sub G C jm))
      have union : insert j.val (B.erase j.val) = B := insert_erase jm
      have small := ih _ sm j.val (child G free j)
        (show j.val ∈ (child G free j).val by simp [child, snoc])
        (fun v m => child_free G free j v (sub m)) (by rw [union]; exact block_pre G C)
      rw [union] at small; convert small using 2
      apply Finset.ext; intro w
      change (_ ∈ cone G _ _ (a.erase _)) ↔ _ ∈ cone G _ _ (B.erase _)
      rw [mem_cone, mem_cone]
      constructor
      · rintro ⟨l, eq, ch, inc⟩; refine ⟨l, eq, ch, ?_⟩; intro v m
        exact mem_erase.mpr ⟨(mem_erase.mp (inc v m)).1,
          chain_stays G C jm l ch (fun u m => mem_of_mem_erase (inc u m)) v m⟩
      · rintro ⟨l, eq, ch, inc⟩; exact ⟨l, eq, ch, fun v m => sub (inc v m)⟩
    let g (i : Kid G a r) := poly (frame V) (branch G free i)
    have den : poly G a ∣ poly (frame V) ((cone G base r a).erase base) := by
      rw [blocks_product G a, branch_factor G free]
      have one := prod_dvd_prod_of_dvd (s := univ) (fun C => poly G (block G C))
        (g ∘ pick) (fun C _ => divides C)
      apply one.trans; change (∏ C, g (pick C)) ∣ ∏ i, g i
      rw [← prod_image inj.injOn]; exact prod_dvd_prod_of_subset _ _ _ (subset_univ _)
    obtain ⟨q, eq⟩ := den; have ratio := identity_core G a r base rm free
    rw [eq] at ratio; refine ⟨q, ?_⟩; apply mul_left_cancel₀ (poly_nonzero G a); rw [ratio]; ring

/-- **Paths starting at the chosen vertex.** The words retained are precisely the
nonempty simple vertex lists whose first entry is `r` and whose successive entries
are adjacent in `G`. Different paths ending at the same vertex remain distinct.

Source: Wan–Wang–Mohammadian, [§1, p. 3](https://arxiv.org/pdf/2103.10580v2#page=3), the vertex set of the rooted path tree. -/
public noncomputable def vertices (r : V) : Finset (Word V) := by
  classical exact univ.filter fun w => w.val.head? = some r ∧ w.val.IsChain G.Adj

/-- **Membership in the path-tree vertex set.** A repetition-free list belongs to the
tree rooted at `r` exactly when its first vertex is `r` and consecutive vertices are adjacent
in the base graph. Paths with the same endpoint are not identified.

Source: Wan–Wang–Mohammadian, [§1, p. 3](https://arxiv.org/pdf/2103.10580v2#page=3). -/
public theorem mem_vertices (r : V) (w : Word V) :
    w ∈ vertices G r ↔ w.val.head? = some r ∧ w.val.IsChain G.Adj := by
  classical simp [vertices]

/-- **The trivial rooted path.** The singleton list `[r]` is a path vertex regardless
of whether the root is isolated.

Source: Wan–Wang–Mohammadian, [§3, preceding Theorem 3.1, p. 8](https://arxiv.org/pdf/2103.10580v2#page=8). -/
@[expose] public def root (r : V) : ↥(vertices G r) :=
  ⟨⟨[r], by simp⟩, (mem_vertices ..).mpr ⟨rfl, by simp⟩⟩

/-- **Godsil's rooted path tree.** On the vertex lists starting at `r`, join two paths
when one is obtained by appending a single vertex to the other. Edges record path
extension, not adjacency of arbitrary pairs of terminal vertices in the base graph.

Source: C. D. Godsil, *Matchings and walks in graphs* (1981) (not read; unverified); Wan–Wang–Mohammadian, [§1, p. 3](https://arxiv.org/pdf/2103.10580v2#page=3). -/
public noncomputable def tree (r : V) : SimpleGraph ↥(vertices G r) :=
  (frame V).induce (vertices G r : Set (Word V))

/-- **Extension adjacency.** The only neighbors of a path are its one-step extensions
and, for a nontrivial path, its unique immediate predecessor.

Source: Wan–Wang–Mohammadian, [§1, p. 3](https://arxiv.org/pdf/2103.10580v2#page=3). -/
public theorem tree_adj (r : V) (p q : ↥(vertices G r)) : (tree G r).Adj p q ↔
    (∃ x, q.val.val = p.val.val ++ [x]) ∨ ∃ x, p.val.val = q.val.val ++ [x] := frame_adj

private lemma cone_root (r : V) : vertices G r = cone G (root G r).val r (univ.erase r) := by
  classical
  ext w; rw [mem_vertices, mem_cone]; obtain ⟨l, nd⟩ := w; cases l with
  | nil => simp [root]
  | cons x l =>
    change (some x = some r ∧ (x :: l).IsChain G.Adj) ↔
      ∃ t, x :: l = [r] ++ t ∧ (r :: t).IsChain G.Adj ∧ ∀ y ∈ t, y ∈ univ.erase r
    simp only [List.singleton_append, List.cons.injEq, Option.some.injEq, mem_erase,
      mem_univ, and_true]
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨l, ⟨rfl, rfl⟩, h, fun y m eq => (List.nodup_cons.mp nd).1 (eq ▸ m)⟩
    · rintro ⟨_, ⟨rfl, rfl⟩, h, _⟩; exact ⟨rfl, h⟩

/-- **The path tree is a tree even for disconnected input.** The simple paths starting
at the chosen root form a connected acyclic graph under one-edge extension. Vertices outside
the component of the chosen root do not occur on these paths.

Source: Wan–Wang–Mohammadian, [§1, p. 3 and §3, p. 8](https://arxiv.org/pdf/2103.10580v2#page=3), the rooted path-tree construction. -/
public theorem isTree (r : V) : (tree G r).IsTree := by
  classical
  refine ⟨((tree G r).connected_iff_exists_forall_reachable).mpr ⟨root G r, ?_⟩,
    frame_acyclic.induce _⟩
  rintro ⟨⟨l, nd⟩, m⟩; induction l using List.reverseRecOn with
  | nil => have := ((mem_vertices ..).mp m).1; contradiction
  | append_singleton l a ih =>
    cases l with
    | nil =>
      have eq := ((mem_vertices ..).mp m).1; change some a = some r at eq
      obtain rfl := Option.some.inj eq; exact .refl _
    | cons x l =>
      let q : Word V := ⟨x :: l, (List.nodup_append.mp nd).1⟩
      have h := (mem_vertices ..).mp m
      have qm : q ∈ vertices G r := (mem_vertices ..).mpr ⟨h.1, List.IsChain.left_of_append h.2⟩
      exact (ih q.prop qm).trans ((tree_adj G r ⟨q, qm⟩ _).mpr (Or.inl ⟨a, rfl⟩)).reachable

private def reindex_erase {A : Type*} [DecidableEq A] (K : SimpleGraph A) (s : Finset A) (v : s) :
    (K.induce (s : Set A)).induce ({v}ᶜ : Set s) ≃g K.induce (↑(s.erase v.val) : Set A) := by
  refine { toEquiv := {
    toFun := fun x => ⟨x.val.val, mem_erase.mpr ⟨fun e => x.prop (Subtype.ext e), x.val.prop⟩⟩
    invFun := fun x => ⟨⟨x.val, (mem_erase.mp x.prop).2⟩,
      fun e => (mem_erase.mp x.prop).1 (congrArg Subtype.val e)⟩
    left_inv := fun _ => rfl, right_inv := fun _ => rfl }, map_rel_iff' := Iff.rfl }

/-- **Removing the trivial path leaves an induced forest.** Delete just the root
vertex of the path tree; all nontrivial paths retain their individual identities.

Source: Wan–Wang–Mohammadian, [§3, Theorem 3.1, p. 8](https://arxiv.org/pdf/2103.10580v2#page=8), the root-deleted tree in the ratio. -/
public noncomputable def forest (r : V) := (tree G r).induce ({root G r}ᶜ : Set ↥(vertices G r))

private lemma chi_tree (r : V) [DecidableRel (tree G r).Adj] :
    ((tree G r).adjMatrix ℤ).charpoly = poly (frame V) (vertices G r) :=
      (isTree G r).isAcyclic.matchingPolynomial_eq_charpoly.symm
private lemma chi_forest (r : V) [DecidableRel (forest G r).Adj] :
    ((forest G r).adjMatrix ℤ).charpoly = poly (frame V) ((vertices G r).erase (root G r).val) := by
  classical
  have h : (forest G r).IsAcyclic := (isTree G r).isAcyclic.induce _
  rw [← h.matchingPolynomial_eq_charpoly]; exact matching_iso (reindex_erase _ _ _)
omit [DecidableRel G.Adj] in
private lemma deleted_poly (r : V) :
    (G.induce ({r}ᶜ : Set V)).matchingPolynomial = poly G (univ.erase r) := by
  classical
  apply matching_iso; refine { toEquiv := {
    toFun := fun x => ⟨x.val, mem_erase.mpr ⟨x.prop, mem_univ _⟩⟩
    invFun := fun x => ⟨x.val, (mem_erase.mp x.prop).1⟩
    left_inv := fun _ => rfl, right_inv := fun _ => rfl }, map_rel_iff' := Iff.rfl }

/-- **Godsil's rooted path-tree identity, without denominators.** The matching
polynomial with the base root removed times the adjacency characteristic polynomial of
the path tree equals the original matching polynomial times the characteristic polynomial
of the root-deleted path tree. This equality in `ℤ[X]` holds even for a disconnected finite base.

Source: C. D. Godsil, *Matchings and walks in graphs* (1981) (not read; unverified); Wan–Wang–Mohammadian, [§3, Theorem 3.1 (Amini), p. 8](https://arxiv.org/pdf/2103.10580v2#page=8), the connected multivariate ratio, with the univariate result attributed there to Godsil. The denominator-free identity for disconnected graphs is proved here. -/
public theorem godsil_identity (r : V) [DecidableRel (tree G r).Adj]
    [DecidableRel (forest G r).Adj] :
    (G.induce ({r}ᶜ : Set V)).matchingPolynomial * ((tree G r).adjMatrix ℤ).charpoly =
    G.matchingPolynomial * ((forest G r).adjMatrix ℤ).charpoly := by
  rw [chi_tree, chi_forest, deleted_poly, ← poly_full G]
  have free (v) (m : v ∈ univ.erase r) : v ∉ (root G r).val.val := by
    simpa [root] using (mem_erase.mp m).1
  have eq := identity_core G (univ.erase r) r (root G r).val (by simp [root]) free
  rw [← cone_root G r, insert_erase (mem_univ r)] at eq
  exact eq

/-- **The matching polynomial divides the path-tree characteristic polynomial.** For a
connected finite graph, its signed matching polynomial divides the adjacency characteristic
polynomial of the tree of paths from any chosen vertex in `ℤ[X]`. Each matching root thus
occurs with at least its original multiplicity, not necessarily exactly that multiplicity.

Source: Godsil, *Matchings and walks in graphs* (1981) (not read; unverified); Wan–Wang–Mohammadian, [§3, Theorem 3.1, p. 8](https://arxiv.org/pdf/2103.10580v2#page=8). -/
public theorem matching_dvd_charpoly (conn : G.Connected) (r : V) [DecidableRel (tree G r).Adj] :
    G.matchingPolynomial ∣ ((tree G r).adjMatrix ℤ).charpoly := by
  rw [chi_tree, ← poly_full G]
  have free (v) (m : v ∈ univ.erase r) : v ∉ (root G r).val.val := by
    simpa [root] using (mem_erase.mp m).1
  have rootSet : insert r (univ.erase r) = univ := insert_erase (mem_univ r)
  have pre : (G.induce (↑(insert r (univ.erase r)) : Set V)).Preconnected := by
    rw [rootSet, coe_univ]
    exact (conn.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective).preconnected
  have d := divides_core G (univ.erase r) r (root G r).val (by simp [root]) free pre
  rw [← cone_root G r, rootSet] at d; exact d

/-- **Division-free evaluation along path extensions.** The arguments are a depth budget,
a set `a` of allowed next vertices, and the current endpoint `r`. At depth zero the result
is `(t,1)`. Each recursive step chooses an allowed neighbor and removes it from `a`. For
the full simple-path tree, start with all vertices except `r` and sufficient depth; the
function does not remove a previously visited vertex unless the caller already excluded it
or a recursive step selected it. No division is needed, even at common zeros.

Source: Wan–Wang–Mohammadian, [§1, p. 3 and Theorem 3.1, p. 8](https://arxiv.org/pdf/2103.10580v2#page=8); this division-free branch evaluation follows by vertex deletion. -/
@[expose] public def evalPair (t : ℤ) : ℕ → Finset V → V → ℤ × ℤ
  | 0, _, _ => (t, 1)
  | n + 1, a, r =>
    let N := a.filter (G.Adj r)
    let h (v : V) := evalPair t n (a.erase v) v
    let P := ∏ v ∈ N, (h v).1
    (t * P - ∑ v ∈ N, (h v).2 * ∏ u ∈ N.erase v, (h u).1, P)

private lemma eval_core (t : ℤ) (n : ℕ) (a : Finset V) (r : V) (base : Word V)
    (free : ∀ v ∈ a, v ∉ base.val) (le : a.card ≤ n) :
    evalPair G t n a r = ((poly (frame V) (cone G base r a)).eval t,
      (poly (frame V) ((cone G base r a).erase base)).eval t) := by
  induction n generalizing a r base with
  | zero =>
    have eq : a = ∅ := card_eq_zero.mp (by omega); subst a
    have rootOnly : cone G base r ∅ = {base} := by
      ext w; rw [mem_cone, mem_singleton]; constructor
      · rintro ⟨l, eq, _, inc⟩; cases l with
        | nil => exact Subtype.ext (by simpa using eq)
        | cons v l => exact (notMem_empty v (inc v (by simp))).elim
      · rintro rfl; exact ⟨[], by simp, by simp, by simp⟩
    classical
    rw [rootOnly, erase_singleton, poly_empty, del (frame V) (mem_singleton_self base)]
    simp [evalPair, poly_empty, filter_singleton]
  | succ n ih =>
    let N := nexts G a r; let H (j : V) := evalPair G t n (a.erase j) j
    have sub (i : Kid G a r) := ih (a.erase i.val) i.val (child G free i) (child_free G free i)
      (by have := card_erase_add_one (mem_filter.mp i.prop).1; omega)
    have one (i : Kid G a r) : (poly (frame V) (branch G free i)).eval t = (H i.val).1 :=
      (congrArg Prod.fst (sub i)).symm
    have two (i : Kid G a r) : (poly (frame V) ((branch G free i).erase (child G free i))).eval t =
        (H i.val).2 :=
      (congrArg Prod.snd (sub i)).symm
    have prodEq : (∏ i : Kid G a r, (H i.val).1) = ∏ j ∈ N, (H j).1 := by rw [← prod_attach N]; rfl
    have smaller (i : Kid G a r) : (∏ j ∈ univ.erase i, (H j.val).1) =
        ∏ j ∈ N.erase i.val, (H j).1 := by
      apply prod_nbij' Subtype.val (fun j => if h : j ∈ N then (⟨j, h⟩ : Kid G a r) else i)
      · intro j jm; exact mem_erase.mpr ⟨fun e => (mem_erase.mp jm).1 (Subtype.ext e), j.prop⟩
      · intro j jm; have m := (mem_erase.mp jm).2; simp [m, (mem_erase.mp jm).1, Subtype.ext_iff]
      · intro j _; split_ifs with h <;> first | rfl | exact (h j.prop).elim
      · intro j jm; simp [(mem_erase.mp jm).2]
      · intro _ _; rfl
    classical
    have tree := del (frame V) (self_mem G base r a); rw [neighbors_eq G free] at tree
    rw [sum_image (show Injective (child G (r := r) free)
      from fun _ _ e => Subtype.ext (snoc_inj e)).injOn] at tree
    rw [tree, branch_factor G free, eval_sub, eval_mul, eval_X, eval_prod, eval_finsetSum]
    simp_rw [one, branch_erase_poly G free, eval_mul, eval_prod, one, two, smaller]
    rw [prodEq]; unfold evalPair; dsimp only
    congr 2
    exact (sum_attach N (fun j => (H j).2 * ∏ u ∈ N.erase j, (H u).1)).symm

/-- **Correctness at every integer argument.** With depth budget `Fintype.card V` and
initial available set `univ.erase r`, the first output is the adjacency characteristic
polynomial of the full rooted path tree evaluated at `t`; the second is that of its
root-deleted forest at `t`. The base graph need not be connected.

Source: Wan–Wang–Mohammadian, [Theorem 3.1, p. 8](https://arxiv.org/pdf/2103.10580v2#page=8); the pruning algorithm and its verification are derived here. -/
public theorem evalPair_correct (t : ℤ) (r : V) [DecidableRel (tree G r).Adj]
    [DecidableRel (forest G r).Adj] :
    evalPair G t (Fintype.card V) (univ.erase r) r =
      (((tree G r).adjMatrix ℤ).charpoly.eval t, ((forest G r).adjMatrix ℤ).charpoly.eval t) := by
  rw [chi_tree, chi_forest]
  have h := eval_core G t (Fintype.card V) (univ.erase r) r (root G r).val
    (fun v m => by simpa [root] using (mem_erase.mp m).1) (card_le_univ _)
  rw [← cone_root G r] at h; exact h


/-- **The same monic factor survives deleting the root.** For connected input, there
is a unique monic integer polynomial which, multiplied by the base matching polynomial,
gives the characteristic polynomial of the path tree. Multiplying the same factor by the
matching polynomial of the base graph without its root gives the characteristic polynomial
of the root-deleted forest. Common roots cause no exceptions.

Source: Wan–Wang–Mohammadian, [Theorem 3.1, p. 8](https://arxiv.org/pdf/2103.10580v2#page=8); combine divisibility with the polynomial ratio identity and monicity. -/
public theorem common_quotient (conn : G.Connected) (r : V) [DecidableRel (tree G r).Adj]
    [DecidableRel (forest G r).Adj] : ∃! q : ℤ[X], q.Monic ∧
      ((tree G r).adjMatrix ℤ).charpoly = G.matchingPolynomial * q ∧
      ((forest G r).adjMatrix ℤ).charpoly = (G.induce ({r}ᶜ : Set V)).matchingPolynomial * q := by
  obtain ⟨q, eq⟩ := matching_dvd_charpoly G conn r
  have nz := G.matchingPolynomial_monic.ne_zero
  have mon := Matrix.charpoly_monic ((tree G r).adjMatrix ℤ)
  rw [eq] at mon
  refine ⟨q, ⟨?_, eq, ?_⟩, ?_⟩
  · simpa only [Monic, leadingCoeff_mul, G.matchingPolynomial_monic.leadingCoeff, one_mul] using mon
  · apply mul_left_cancel₀ nz; have h := godsil_identity G r; rw [eq] at h
    rw [← h]; ring
  · intro y ok; exact mul_left_cancel₀ nz (ok.2.1.symm.trans eq)

end SimpleGraph.GodsilPathTree
