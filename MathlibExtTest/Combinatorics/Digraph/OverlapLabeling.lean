/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.OverlapLabeling
import Mathlib.Tactic

/-!
# Tests for overlap labelings, readability and the HUB number

Concrete checks of every definition of `MathlibExt.Combinatorics.Digraph.OverlapLabeling`, with
positive and negative examples. The running bipartite example `p4` is the path
`v₀ - u₀ - v₁ - u₁` on `Fin 2 ⊕ Fin 2` (every edge except `u₁ v₀`), and `k22` is the complete
bipartite graph on two plus two vertices.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.Digraph.OverlapLabeling

open MathlibExt.Combinatorics.Digraph.OverlapReadability

/-! ### Overlaps -/

example : OverlapsBy [1, 2, 3] [2, 3, 4] 2 := by decide
example : ¬ OverlapsBy [1, 2, 3] [2, 3, 4] 1 := by decide
example : ¬ OverlapsBy [1, 2] [3, 4] 3 := by decide
example : ¬ OverlapsBy [1, 2] [2, 3] 0 := by decide
example : ¬ OverlapsBy [1, 2] [1, 2] 3 := by decide

theorem ov_ex1 : ov [1, 2, 3] [2, 3, 4] = 2 :=
  (ov_eq_iff (by norm_num)).mpr ⟨by decide, fun j hj => by interval_cases j <;> decide⟩

theorem ov_ex2 : ov [1, 2, 1] [1, 2, 5] = 1 :=
  (ov_eq_iff (by norm_num)).mpr ⟨by decide, fun j hj => by interval_cases j; decide⟩

/-- The shortest overlap of a string with itself, not the full one. -/
theorem ov_self_ex : ov [1, 2, 1] [1, 2, 1] = 1 :=
  (ov_eq_iff (by norm_num)).mpr ⟨by decide, fun j hj => by interval_cases j; decide⟩

theorem ov_ex3 : ov [1, 2] [3, 4] = 0 := by
  by_contra h
  obtain ⟨i, hi, h⟩ := ov_pos_iff_exists_lt.mp (Nat.pos_of_ne_zero h)
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> revert h <;> decide

/-! ### Digraph labelings and readability -/

/-- The digraph on `Fin 2` with the single arc `0 → 1`. -/
def arc01 : Digraph (Fin 2) := ⟨fun i j => i = 0 ∧ j = 1⟩

instance : DecidableRel arc01.Adj := fun i j => by unfold arc01; infer_instance

/-- Labels `01` and `12`. -/
def lab : Fin 2 → List ℕ := fun i => if i = 0 then [0, 1] else [1, 2]

theorem lab_injective : Function.Injective lab := by decide

theorem isOverlapLabeling_arc01 : IsOverlapLabeling arc01 lab 2 := by
  refine ⟨by decide, fun u v => ?_⟩
  rw [ov_pos_lt_iff]
  revert u v
  decide

/-- The same labels do not label the reversed arc `1 → 0`. -/
theorem not_isOverlapLabeling_arc10 :
    ¬ IsOverlapLabeling (⟨fun i j => i = 1 ∧ j = 0⟩ : Digraph (Fin 2)) lab 2 := by
  intro h
  exact absurd (ov_pos_lt_iff.mp ((h.2 1 0).mp ⟨rfl, rfl⟩)) (by decide)

/-- No labeling of length `1` has a proper overlap. -/
theorem not_isOverlapLabeling_one {β : Type} (ℓ : Fin 2 → List β) :
    ¬ IsOverlapLabeling arc01 ℓ 1 := by
  intro h
  have := ((h.2 0 1).mp (by decide))
  have := overlapsBy_ov this.1
  have := this.le_left
  rw [h.1] at this
  omega

theorem readability_arc01 : readability arc01 = 2 := by
  apply le_antisymm (readability_le lab_injective isOverlapLabeling_arc01)
  change 2 ≤ readability arc01
  obtain ⟨β, ℓ, -, h⟩ := readability_spec arc01
  by_contra hlt
  have h1 := (h.2 0 1).mp (by decide)
  have := (overlapsBy_ov h1.1).le_left
  rw [h.1] at this
  omega

/-- Labels of different lengths. -/
def lab3 : Fin 2 → List ℕ := fun i => if i = 0 then [0, 1] else [1, 2, 3]

/-- The length clause fails although the adjacency clause would hold. -/
theorem not_isOverlapLabeling_lab3 : ¬ IsOverlapLabeling arc01 lab3 2 :=
  fun h => absurd (h.1 1) (by decide)

/-- The digraph on `Fin 2` with no arcs. -/
def noArc : Digraph (Fin 2) := ⟨fun _ _ => False⟩

/-- Injectivity forces length `1` on the arc-free digraph with two vertices. -/
theorem readability_noArc : readability noArc = 1 := by
  have hl : IsOverlapLabeling noArc (fun i : Fin 2 => [(i : ℕ)]) 1 :=
    ⟨fun _ => rfl, fun u v => ⟨False.elim, fun h => absurd h.2 (by have := h.1; omega)⟩⟩
  apply le_antisymm (readability_le (by decide) hl)
  change 1 ≤ readability noArc
  obtain ⟨β, ℓ, hinj, h⟩ := readability_spec noArc
  by_contra h0
  have e : readability noArc = 0 := by omega
  rw [e] at h
  exact absurd (hinj ((List.length_eq_zero_iff.mp (h.1 0)).trans
    (List.length_eq_zero_iff.mp (h.1 1)).symm)) (by decide)

/-! ### Bipartite labelings and readability -/

/-- The path `v₀ - u₀ - v₁ - u₁`: every pair except `(u₁, v₀)` is an edge. -/
def p4 : Fin 2 → Fin 2 → Prop := fun u v => ¬ (u = 1 ∧ v = 0)

instance : DecidableRel p4 := fun u v => by unfold p4; infer_instance

/-- The complete bipartite graph `K₂,₂`. -/
def k22 : Fin 2 → Fin 2 → Prop := fun _ _ => True

instance : DecidableRel k22 := fun u v => by unfold k22; infer_instance

/-- Left labels `12`, `32` and right labels `12`, `25` for the path. -/
def p4s : Fin 2 → List ℕ := fun i => if i = 0 then [1, 2] else [3, 2]

/-- Right labels of the path. -/
def p4p : Fin 2 → List ℕ := fun i => if i = 0 then [1, 2] else [2, 5]

theorem isBipOverlapLabeling_p4 : IsBipOverlapLabeling p4 p4s p4p 2 := by
  refine ⟨by decide, by decide, fun u v => ?_⟩
  rw [ov_pos_iff_exists_lt]
  revert u v
  decide

theorem not_isBipOverlapLabeling_k22 : ¬ IsBipOverlapLabeling k22 p4s p4p 2 := by
  intro h
  have := (h.2.2 1 0).mp trivial
  exact absurd (ov_pos_iff_exists_lt.mp this) (by decide)

theorem isBipOverlapLabeling_k22 :
    IsBipOverlapLabeling k22 (fun _ => [0]) (fun _ => [0]) 1 := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun u v => ?_⟩
  rw [ov_pos_iff_exists_lt]
  revert u v
  decide

theorem bipReadability_k22 : bipReadability k22 = 1 := by
  apply le_antisymm (bipReadability_le isBipOverlapLabeling_k22)
  change 1 ≤ bipReadability k22
  obtain ⟨β, ℓs, ℓp, h⟩ := bipReadability_spec k22
  by_contra h0
  have hpos := (h.2.2 0 0).mp trivial
  have := (overlapsBy_ov hpos).le_left
  rw [h.1] at this
  omega

/-! ### Bicliques, layers, twins and the HUB rule -/

example : bipAdj p4 (.inl 0) (.inr 0) := (by decide : p4 0 0)
example : bipAdj p4 (.inr 1) (.inl 1) := (by decide : p4 1 1)
example : ¬ bipAdj p4 (.inl 1) (.inr 0) := (by decide : ¬ p4 1 0)
example : ¬ bipAdj p4 (.inl 0) (.inl 1) := fun h => h

theorem isBicliqueUnion_k22 : IsBicliqueUnion k22 :=
  isBicliqueUnion_iff.mpr fun _ _ _ _ _ _ _ => trivial

theorem not_isBicliqueUnion_p4 : ¬ IsBicliqueUnion p4 := by
  rw [isBicliqueUnion_iff]
  intro h
  exact absurd (h 1 0 1 0 (by decide) (by decide) (by decide)) (by decide)

/-- Weight `2` on the edge `u₀ v₀` and `1` elsewhere. -/
def wGood : Fin 2 → Fin 2 → ℕ := fun u v => if u = 0 ∧ v = 0 then 2 else 1

/-- Weight `1` on the edge `u₀ v₀` and `2` elsewhere. -/
def wBad : Fin 2 → Fin 2 → ℕ := fun u v => if u = 0 ∧ v = 0 then 1 else 2

example : layer p4 wGood 2 0 0 := by decide
example : ¬ layer p4 wGood 2 0 1 := by decide
example : layer p4 wGood 1 1 1 := by decide
example : ¬ layer p4 wGood 1 1 0 := by decide

theorem isDecomposition_wGood : IsDecomposition p4 wGood 2 := by
  unfold IsDecomposition; decide

theorem not_isDecomposition_wGood_one : ¬ IsDecomposition p4 wGood 1 := by
  unfold IsDecomposition; decide

example : IsTwinLeft k22 0 1 := fun _ => Iff.rfl
example : ¬ IsTwinLeft p4 0 1 := fun h => absurd ((h 0).mp (by decide)) (by decide)
example : IsTwinRight k22 0 1 := fun _ => Iff.rfl
example : ¬ IsTwinRight p4 0 1 := fun h => absurd ((h 1).mpr (by decide)) (by decide)
example : ¬ IsTwinLeft p4 1 0 := fun h => absurd ((h 0).mpr (by decide)) (by decide)
example : ¬ IsTwinRight p4 1 0 := fun h => absurd ((h 1).mp (by decide)) (by decide)

theorem isHUBDecomposition_wGood : IsHUBDecomposition p4 wGood 2 := by
  refine ⟨isDecomposition_wGood, fun i hi hi2 => ?_, fun i hi hi2 j hj hji => ?_⟩
  · rw [isBicliqueUnion_iff]
    interval_cases i <;> revert hi <;> decide
  · obtain rfl : i = 2 := by omega
    obtain rfl : j = 1 := by omega
    refine ⟨fun u u' hne ⟨v, hv⟩ htw => ?_, fun v v' hne ⟨u, hu⟩ htw => ?_⟩
    · exact absurd ((htw v).mp hv) (by clear htw; revert u u' v hv hne; decide)
    · exact absurd ((htw u).mp hu) (by clear htw; revert u v v' hu hne; decide)

/-- With weight `2` on both edges at `v₁`, the twins `u₀`, `u₁` of the top layer are not twins
in the bottom layer, so the twin condition fails. -/
theorem not_isHUBDecomposition_wBad : ¬ IsHUBDecomposition p4 wBad 2 := by
  rintro ⟨-, -, htw⟩
  have h := (htw 2 le_rfl le_rfl 1 le_rfl (by norm_num)).1 0 1 (by decide) ⟨1, by decide⟩
    (fun v => by revert v; decide)
  exact absurd ((h 0).mp (by decide)) (by decide)

/-- All weights `1` fail the biclique condition on the path. -/
theorem not_isHUBDecomposition_one : ¬ IsHUBDecomposition p4 (fun _ _ => 1) 1 := by
  rintro ⟨-, hb, -⟩
  have := isBicliqueUnion_iff.mp (hb 1 le_rfl le_rfl)
  exact absurd (this 1 0 1 0 (by decide) (by decide) (by decide)) (by decide)

/-- The perfect matching `u₀ v₀`, `u₁ v₁`. -/
def diag : Fin 2 → Fin 2 → Prop := fun u v => u = v

instance : DecidableRel diag := fun u v => by unfold diag; infer_instance

/-- In the empty top layer every pair is a pair of isolated twins; the twin condition asks only
about twins that have a neighbour there, so the constant weight `1` with size `2` is accepted. -/
theorem isHUBDecomposition_diag : IsHUBDecomposition diag (fun _ _ => 1) 2 := by
  refine ⟨fun u v h => ⟨le_rfl, by norm_num⟩, fun i hi hi2 => ?_, fun i hi hi2 j hj hji => ?_⟩
  · rw [isBicliqueUnion_iff]
    intro u u' v v' h1 h2 h3
    exact ⟨by have := h1.1; have := h2.1; have := h3.1; simp_all [diag], h1.2⟩
  · refine ⟨fun u u' _ ⟨v, hv⟩ _ => ?_, fun v v' _ ⟨u, hu⟩ _ => ?_⟩
    · have h2 : 1 = i := hv.2
      omega
    · have h2 : 1 = i := hu.2
      omega

/-- The constant weight `2` puts the whole path in one layer, which is no union of bicliques. -/
theorem not_isHUBDecomposition_two : ¬ IsHUBDecomposition p4 (fun _ _ => 2) 2 := by
  rintro ⟨-, hb, -⟩
  have := isBicliqueUnion_iff.mp (hb 2 (by norm_num) le_rfl)
  exact absurd (this 1 0 1 0 ⟨by decide, rfl⟩ ⟨by decide, rfl⟩ ⟨by decide, rfl⟩).1 (by decide)

theorem hub_p4 : hub p4 = 2 := by
  apply le_antisymm (hub_le isHUBDecomposition_wGood)
  by_contra h
  exact not_isBicliqueUnion_p4 ((hub_le_one_iff p4).mp (by omega))

theorem hub_k22 : hub k22 = 1 := by
  apply le_antisymm ((hub_le_one_iff k22).mpr isBicliqueUnion_k22)
  obtain ⟨w, hdec, -⟩ := hub_spec k22
  exact (hdec 0 0 trivial).1.trans (hdec 0 0 trivial).2

theorem hub_empty : hub (fun _ _ : Fin 2 => False) = 0 :=
  Nat.le_zero.mp (hub_le (w := fun _ _ => 0) ⟨fun _ _ h => h.elim, fun _ h h' => by omega,
    fun _ h h' => by omega⟩)

theorem bipReadability_p4 : bipReadability p4 = 2 := by
  apply le_antisymm (bipReadability_le isBipOverlapLabeling_p4)
  have := hub_le_bipReadability p4
  rw [hub_p4] at this
  exact this

/-- The overlap decomposition of the path labeling satisfies the HUB rule. -/
example : IsHUBDecomposition p4 (fun u v => ov (p4s u) (p4p v)) 2 :=
  isHUBDecomposition_ovDecomposition isBipOverlapLabeling_p4

/-- The bipartite transformation of Theorem 2.1 on the single arc. -/
example : bipReadability arc01.Adj < readability arc01 :=
  bipReadability_lt_readability arc01 (Or.inr ⟨0, 1, rfl, rfl⟩)

end MathlibExtTest.Combinatorics.Digraph.OverlapLabeling
