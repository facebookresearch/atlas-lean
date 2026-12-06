/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for the refutation of Steffen's circular flow conjecture

We derive from `circularFlowOddRegularGraphs_refuted` an explicit counterexample statement: some
`(2t + 1)`-graph with `t > 1` has no nowhere-zero flow at all, or circular flow number above
`2 + 2/t`. For contrast, the dipole with five parallel edges is a `5`-graph that satisfies the
conclusion of the conjecture for `t = 2`: it has a nowhere-zero `5/2`-flow, and every nowhere-zero
`r`-flow on it has `r ≥ 2`, so its circular flow number is at most `5/2 ≤ 3`.
-/

namespace MathlibExtTest.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997

open SimpleGraph MathlibExt.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997Wanted

/-- Some `(2t + 1)`-graph with `t > 1` either admits no nowhere-zero flow or has circular flow
number greater than `2 + 2/t`. -/
theorem exists_counterexample : ∃ t : ℕ, 1 < t ∧ ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
    (M : EdgeIndexedMultigraph V E), IsRGraph M (2 * t + 1) ∧
      ({r : ℝ | HasNowhereZeroFlow M r} = ∅ ∨
        2 + 2 / (t : ℝ) < sInf {r : ℝ | HasNowhereZeroFlow M r}) := by
  by_contra h
  apply circularFlowOddRegularGraphs_refuted
  intro t ht V E _ _ M hM
  have hcase := fun hc => h ⟨t, ht, V, E, inferInstance, inferInstance, M, hM, hc⟩
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact hcase (Or.inl (Set.not_nonempty_iff_eq_empty.mp hne))
  · by_contra hlt
    exact hcase (Or.inr (lt_of_not_ge hlt))

/-- The dipole: two vertices joined by five parallel edges. -/
private def dipole : EdgeIndexedMultigraph (Fin 2) (Fin 5) where
  ends _ := s(0, 1)
  loopless _ v h := by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      exact absurd (h1.trans h2.symm) (by decide)

private theorem mem_dipole_ends (v : Fin 2) (e : Fin 5) : v ∈ dipole.ends e := by
  change v ∈ s((0 : Fin 2), 1)
  revert v
  decide

/-- Both vertices of the dipole have degree `5`, and the only vertex sets of odd size, the
singletons, are left by all five edges. -/
private theorem dipole_isRGraph : IsRGraph dipole 5 := by
  refine ⟨fun v => ?_, fun X hX => ?_⟩
  · rw [EdgeIndexedMultigraph.degree]
    have : {e | dipole.Inc v e} = Set.univ := Set.eq_univ_of_forall (mem_dipole_ends v)
    rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · have hle : X.card ≤ 2 := by simpa using X.card_le_univ
    have hcard : X.card = 1 := by
      obtain ⟨k, hk⟩ := hX
      omega
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    have hne : ∀ a : Fin 2, a + 1 ≠ a := by decide
    have : {e | ∃ u ∈ dipole.ends e, ∃ w ∈ dipole.ends e,
        u ∈ (({a} : Finset (Fin 2)) : Set (Fin 2)) ∧
          w ∉ (({a} : Finset (Fin 2)) : Set (Fin 2))} = Set.univ :=
      Set.eq_univ_of_forall fun e =>
        ⟨a, mem_dipole_ends a e, a + 1, mem_dipole_ends _ e, by simp, by simp [hne a]⟩
    rw [cutSize, this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- A nowhere-zero `5/2`-flow on the dipole: all edges point to vertex `1`, three of them carry
`1` and two carry `-3/2`. -/
private theorem dipole_hasNowhereZeroFlow : HasNowhereZeroFlow dipole (5 / 2) := by
  refine ⟨fun _ => 1, fun e => if e.val < 3 then 1 else -3 / 2, fun e => mem_dipole_ends 1 e,
    fun e => ?_, ?_⟩
  · simp only
    split_ifs <;> norm_num
  · rw [Fin.forall_fin_two]
    constructor <;> simp [Fin.sum_univ_five, dipole] <;> norm_num

/-- Every nowhere-zero `r`-flow on the dipole has `r ≥ 2`. -/
private theorem two_le_of_dipole {r : ℝ} (h : HasNowhereZeroFlow dipole r) : 2 ≤ r := by
  obtain ⟨_, φ, _, hφ, _⟩ := h
  linarith [(hφ 0).1, (hφ 0).2]

/-- The dipole satisfies the conclusion of Steffen's conjecture for `t = 2`. -/
private theorem dipole_conclusion : {r : ℝ | HasNowhereZeroFlow dipole r}.Nonempty ∧
    sInf {r : ℝ | HasNowhereZeroFlow dipole r} ≤ 2 + 2 / ((2 : ℕ) : ℝ) := by
  have hmem : (5 / 2 : ℝ) ∈ {r : ℝ | HasNowhereZeroFlow dipole r} := dipole_hasNowhereZeroFlow
  refine ⟨⟨_, hmem⟩, ?_⟩
  calc sInf {r : ℝ | HasNowhereZeroFlow dipole r} ≤ 5 / 2 :=
        csInf_le ⟨2, fun r hr => two_le_of_dipole hr⟩ hmem
    _ ≤ 2 + 2 / ((2 : ℕ) : ℝ) := by norm_num

end MathlibExtTest.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997
