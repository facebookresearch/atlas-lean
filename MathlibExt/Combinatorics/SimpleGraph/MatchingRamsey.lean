/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.Ramsey
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Two-color Ramsey numbers of matchings

In a nonmonochromatic complete graph, two incident edges of different colors can be reserved.
Removing their three vertices reduces both required matching sizes by one. Conversely,
a clique on $2m-1$ vertices together with $n-1$ isolated vertices avoids a red matching of
size $m$, and every blue edge uses one of the isolated vertices.

For the chromatic-host form, pass to the color classes of an optimal proper vertex coloring.
Every pair of classes has a host edge between them, and a matching between classes lifts back
to a matching on distinct vertices.
-/

open Finset
namespace SimpleGraph

/-- **Graph of disjoint edges.** The graph $mK_2$ consists of $m$ pairwise disjoint edges: its
vertices are the two ends of each of $m$ labelled pairs and only the ends of one pair are adjacent.

Source: E. J. Cockayne and P. J. Lorimer, *The Ramsey number for stripes*,
[p. 252, definition preceding the theorem](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/0B84991BE6C434490854CB6BD757EF8D/S1446788700029554a.pdf/ramsey_number_for_stripes.pdf#page=1). -/
@[expose] public def matchingGraph (m : ℕ) : SimpleGraph (Fin m × Bool) :=
  (⊥ : SimpleGraph (Fin m)) □ (⊤ : SimpleGraph Bool)

namespace MatchingRamsey

variable {V : Type*} {G : SimpleGraph V}

private lemma copy_iff {m : ℕ} : matchingGraph m ⊑ G ↔
    ∃ f : Fin m × Bool ↪ V, ∀ i, G.Adj (f (i, false)) (f (i, true)) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toEmbedding, fun i => f.toHom.map_adj (by simp [matchingGraph])⟩
  · rintro ⟨f, hf⟩
    refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    obtain ⟨hne, rfl⟩ : a ≠ b ∧ i = j := by simpa [matchingGraph] using h
    cases a <;> cases b <;> first | exact (hne rfl).elim | exact hf _ | exact (hf _).symm

private lemma one_edge {x y : V} (h : G.Adj x y) : matchingGraph 1 ⊑ G := by
  apply copy_iff.mpr
  refine ⟨⟨fun p => if p.2 then y else x, ?_⟩, by simpa⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  have := Subsingleton.elim i j
  cases a <;> cases b <;> simp_all [h.ne, h.ne.symm]

private lemma add_edge {m : ℕ} (T : Finset V) (h : matchingGraph m ⊑ G.induce (T : Set V))
    {x y : V} (hx : x ∉ T) (hy : y ∉ T) (hxy : G.Adj x y) : matchingGraph (m + 1) ⊑ G := by
  classical
  obtain ⟨f, hf⟩ := copy_iff.mp h
  let g (p : Fin (m + 1) × Bool) : V :=
    Fin.cases (if p.2 then y else x) (fun i => (f (i, p.2)).val) p.1
  have fresh (a : Bool) (i : Fin m) (b : Bool) : (if a then y else x) ≠ (f (i, b)).val := by
    have hm := (f (i, b)).prop
    cases a <;> simp_all <;> grind
  apply copy_iff.mpr
  refine ⟨⟨g, ?_⟩, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ he
    cases i using Fin.cases <;> cases j using Fin.cases
    · cases a <;> cases b <;> simp_all [g, hxy.ne, hxy.ne.symm]
    · exact (fresh _ _ _ he).elim
    · exact (fresh _ _ _ he.symm).elim
    · rename_i i j
      change (f (i, a)).val = (f (j, b)).val at he
      exact congrArg (fun p : Fin m × Bool => (p.1.succ, p.2)) (f.injective (Subtype.ext he))
  · intro i; cases i using Fin.cases
    · exact hxy
    · exact hf _

private lemma monochrome_or_cherry (R B : SimpleGraph V)
    (hc : ∀ x y, x ≠ y → R.Adj x y ∨ B.Adj x y) :
    R = ⊤ ∨ B = ⊤ ∨ ∃ x y z, R.Adj x y ∧ B.Adj y z ∧ x ≠ z := by
  by_contra! h
  obtain ⟨hR, hB, hn⟩ := h
  obtain ⟨a, b, hab, hnB⟩ := ne_top_iff_exists_not_adj.mp hB
  have hr := (hc a b hab).resolve_right hnB
  have all {u v : V} (he : R.Adj u v) {w : V} (hne : u ≠ w) : R.Adj u w := by
    by_cases hw : v = w
    · exact hw ▸ he
    · exact (hc u w hne).resolve_right (fun hblue => hw (hn v u w he.symm hblue))
  apply hR
  refine top_unique fun u v huv => ?_
  by_cases hu : u = a
  · subst u; exact all hr huv
  · exact all (all hr (Ne.symm hu)).symm huv

private lemma matching_top [Fintype V] (m : ℕ) (hm : 2 * m ≤ Fintype.card V) :
    matchingGraph m ⊑ (⊤ : SimpleGraph V) :=
  isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hm))

private lemma upper (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) {V : Type*} [Fintype V]
    (R B : SimpleGraph V) (hc : ∀ x y, x ≠ y → R.Adj x y ∨ B.Adj x y)
    (hs : 2 * m + n - 1 ≤ Fintype.card V) : matchingGraph m ⊑ R ∨ matchingGraph n ⊑ B := by
  classical
  induction n generalizing V m with
  | zero => omega
  | succ n ih =>
    rcases monochrome_or_cherry R B hc with rfl | rfl | ⟨x, y, z, hxy, hyz, hxz⟩
    · exact Or.inl (matching_top _ (by omega))
    · exact Or.inr (matching_top _ (by omega))
    cases n with
    | zero => exact Or.inr (one_edge hyz)
    | succ n =>
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      let T : Finset V := {x, y, z}ᶜ
      have hT : T.card + 3 = Fintype.card V := by
        have := card_add_card_compl ({x, y, z} : Finset V)
        simp only [card_insert_of_notMem, mem_insert, mem_singleton, hxy.ne, hyz.ne, hxz,
          or_self, not_false_eq_true, card_singleton] at this
        change ({x, y, z}ᶜ : Finset V).card + 3 = _
        omega
      have := ih m (by omega) (by omega) (R.induce (T : Set V)) (B.induce (T : Set V))
        (fun a b h => hc a b (fun e => h (Subtype.ext e)))
        (by simpa using (by omega : 2 * m + (n + 1) - 1 ≤ T.card))
      rcases this with h | h
      · exact Or.inl (add_edge T h (by simp [T]) (by simp [T]) hxy)
      · exact Or.inr (add_edge T h (by simp [T]) (by simp [T]) hyz)

-- Color just the edges inside the first 2m-1 vertices red. A blue matching injects
-- into the remaining n-1 vertices by picking one outside endpoint of each edge.
private lemma lower (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∃ R : SimpleGraph (Fin (2 * m + n - 2)), ¬matchingGraph m ⊑ R ∧ ¬matchingGraph n ⊑ Rᶜ := by
  classical
  let L := 2 * m - 1
  let N := 2 * m + n - 2
  let R : SimpleGraph (Fin N) :=
    { Adj := fun u v => u ≠ v ∧ u.val < L ∧ v.val < L
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨R, ?_, ?_⟩
  · intro h
    obtain ⟨f, hf⟩ := copy_iff.mp h
    have small (p : Fin m × Bool) : (f p).val < L := by
      obtain ⟨i, a⟩ := p
      cases a
      · exact (hf i).2.1
      · exact (hf i).2.2
    let g (p : Fin m × Bool) : Fin L := ⟨_, small p⟩
    have hj : Function.Injective g := fun i j e => f.injective
      (Fin.ext (show (g i).val = (g j).val from congrArg Fin.val e))
    have hc := Fintype.card_le_of_injective g hj
    simp [L, Fintype.card_prod] at hc
    omega
  · intro h
    obtain ⟨f, hf⟩ := copy_iff.mp h
    have outside (i : Fin n) : ∃ b : Bool, L ≤ (f (i, b)).val := by
      by_contra! hh
      have hadj := (compl_adj ..).mp (hf i)
      exact hadj.2 ⟨hadj.1, hh false, hh true⟩
    choose b hb using outside
    let g (i : Fin n) : Fin (n - 1) := ⟨(f (i, b i)).val - L, by
      have bound : (f (i, b i)).val < 2 * m + n - 2 := (f (i, b i)).isLt
      have lo : 2 * m - 1 ≤ (f (i, b i)).val := hb i
      change (f (i, b i)).val - (2 * m - 1) < n - 1
      omega⟩
    have hj : Function.Injective g := by
      intro i j he
      have eq := congrArg Fin.val he
      change (f (i, b i)).val - L = (f (j, b j)).val - L at eq
      have hi := hb i
      have hj := hb j
      have eqv : f (i, b i) = f (j, b j) := Fin.ext (by omega)
      exact congrArg Prod.fst (f.injective eqv)
    have hc := Fintype.card_le_of_injective g hj
    simp at hc
    omega

-- Each edge of a matching between color classes can be lifted independently: distinct
-- classes force all chosen endpoints to be distinct.
private lemma lift_matching {W : Type*} {k : ℕ} (c : V → W) (G : SimpleGraph V)
    (hm : matchingGraph k ⊑ G.map c) : matchingGraph k ⊑ G := by
  classical
  obtain ⟨f, hf⟩ := copy_iff.mp hm
  choose x y hxy hx hy using fun i => ((map_adj' c G _ _).mp (hf i)).2
  let g (p : Fin k × Bool) : V := if p.2 then y p.1 else x p.1
  have hg (p : Fin k × Bool) : c (g p) = f p := by
    obtain ⟨i, a⟩ := p
    cases a
    · exact hx i
    · exact hy i
  have hj : Function.Injective g := fun u v e =>
    f.injective ((hg u).symm.trans ((congrArg c e).trans (hg v)))
  exact copy_iff.mpr ⟨⟨g, hj⟩, fun i => hxy i⟩

end MatchingRamsey

open MatchingRamsey in
/-- **Two-color Ramsey number of matchings.** For integers $1 \le n \le m$, the Ramsey number
of a red matching with $m$ edges against a blue matching with $n$ edges is $2m+n-1$.

Source: E. J. Cockayne and P. J. Lorimer, *The Ramsey number for stripes*, J. Austral. Math.
Soc. 19 (1975), [main theorem, p. 252](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/0B84991BE6C434490854CB6BD757EF8D/S1446788700029554a.pdf/ramsey_number_for_stripes.pdf#page=1),
specialized to two colors. -/
public theorem graphPairRamsey_matchingGraph (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    graphPairRamsey (matchingGraph m) (matchingGraph n) = 2 * m + n - 1 := by
  classical
  rw [graphPairRamsey_eq_sInf]
  have hu (R : SimpleGraph (Fin (2 * m + n - 1))) :
      matchingGraph m ⊑ R ∨ matchingGraph n ⊑ Rᶜ := upper m n hn hnm R Rᶜ
        (fun x y h => or_iff_not_imp_left.mpr (fun h' => (compl_adj ..).mpr ⟨h, h'⟩)) (by simp)
  refine le_antisymm (Nat.sInf_le hu) (le_csInf ⟨_, hu⟩ ?_)
  intro p hp
  by_contra! hlt
  obtain ⟨R, hR, hB⟩ := lower m n hn hnm
  exact (pairRamsey_mono (by omega : p ≤ 2 * m + n - 2) hp R).elim hR hB

open MatchingRamsey in
/-- **Monochromatic matchings in a high-chromatic host.** Fix $1 \le n \le m$. If a finite
simple graph has chromatic number at least $2m+n-1$, every red-blue edge coloring contains
an $m$-edge red matching or an $n$-edge blue matching.

Source: A. Bialostocki and A. Gyárfás, *Replacing the host $K_n$ by $n$-chromatic graphs in
Ramsey-type results*, [Theorem 2, p. 3](https://arxiv.org/pdf/1506.04495#page=3),
specialized to two colors; Remark 3 on pp. 5–6 describes the color-class argument. -/
public theorem matchingGraph_of_le_chromaticNumber {V : Type*} [Finite V] (G : SimpleGraph V)
    (m n : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) (hχ : ((2 * m + n - 1 : ℕ) : ℕ∞) ≤ G.chromaticNumber)
    (C : G.EdgeLabeling Bool) :
    matchingGraph m ⊑ C.labelGraph false ∨ matchingGraph n ⊑ C.labelGraph true := by
  classical
  let : Fintype V := Fintype.ofFinite _
  let k := G.chromaticNumber.toNat
  have hk : (k : ℕ∞) = G.chromaticNumber := ENat.natCast_toNat
    (G.chromaticNumber_le_card.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨c⟩ := G.colorable_chromaticNumber_of_fintype
  let Q := G.map c
  have hhom : G →g Q := ⟨c, fun h => map_adj_apply' h (c.valid h)⟩
  have hQ : Q = ⊤ := Q.eq_top_of_chromaticNumber_eq_card (le_antisymm Q.chromaticNumber_le_card (by
    rw [Fintype.card_fin]; change (k : ℕ∞) ≤ Q.chromaticNumber
    rw [hk]; exact chromaticNumber_mono_of_hom hhom))
  have hcover (i j : Fin k) (hne : i ≠ j) :
      ((C.labelGraph false).map c).Adj i j ∨ ((C.labelGraph true).map c).Adj i j := by
    have he : Q.Adj i j := hQ ▸ hne
    obtain ⟨x, y, hxy, hx, hy⟩ := ((map_adj' c G _ _).mp he).2
    cases hcol : C.get x y hxy
    · exact Or.inl ⟨hne, x, y, (EdgeLabeling.labelGraph_adj _ _).mpr ⟨hxy, hcol⟩, hx, hy⟩
    · exact Or.inr ⟨hne, x, y, (EdgeLabeling.labelGraph_adj _ _).mpr ⟨hxy, hcol⟩, hx, hy⟩
  have hsize : 2 * m + n - 1 ≤ Fintype.card (Fin k) := by
    rw [← hk] at hχ
    rw [Fintype.card_fin]; exact_mod_cast hχ
  exact (upper m n hn hnm _ _ hcover hsize).imp (lift_matching c _) (lift_matching c _)

end SimpleGraph
