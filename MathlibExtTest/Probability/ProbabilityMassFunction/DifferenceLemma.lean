/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.DifferenceLemma
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

/-!
# Tests for the difference lemma for events under a probability mass function

* Four equally likely outcomes with `W₀ = {0, 1}`, `W₁ = {0}` and `Z = {1}`: the lemma applies,
  in both its `ℝ≥0∞` and its real form, and its bound `1/4` is attained.
* Without `W₀ \ Z = W₁ \ Z` the bound fails: `{0}` and `∅` differ by `1/4`, while `Z = ∅`.
* Two events that agree outside a null bad event have the same probability.
* Two experiments on four equally likely coins, the first outputting the coin and the second
  outputting `0` on the coin `3`: they agree outside `{3}`, the lemma applies, and for the event
  `{3}` its bound `1/4` is attained; with the empty bad event the bound fails.
* Identical experiments: the empty bad event suffices.
* Two probability mass functions on `Fin 3`, uniform on `{0, 1}` and on `{0, 2}`: they agree
  outside `{1, 2}`, give that set the same probability `1/2`, and the event `{1}` attains the
  two-distribution bound.
-/

@[expose] public section

namespace MathlibExtTest.Probability.ProbabilityMassFunction.DifferenceLemma

/-- Four equally likely outcomes. -/
noncomputable def unif4 : PMF (Fin 4) := PMF.uniformFintype (Fin 4)

/-- Under `unif4`, an event given by a finite set has probability its size over `4`. -/
theorem toReal_toOuterMeasure_unif4 (s : Finset (Fin 4)) :
    (unif4.toOuterMeasure (s : Set (Fin 4))).toReal = s.card / 4 := by
  rw [PMF.toOuterMeasure_apply_finset]
  simp only [unif4, PMF.uniformFintype_apply, Fintype.card_fin,
    Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, Nat.cast_ofNat, div_eq_mul_inv]

/-- The one-sided form applies to `W₀ = {0, 1}`, `W₁ = {0}` and `Z = {1}`. -/
example : unif4.toOuterMeasure {0, 1} ≤ unif4.toOuterMeasure {0} + unif4.toOuterMeasure {1} :=
  PMF.toOuterMeasure_le_add_of_sdiff_eq unif4 (by ext x; fin_cases x <;> simp)

/-- The difference lemma applies to `W₀ = {0, 1}`, `W₁ = {0}` and `Z = {1}`, since
`{0, 1} \ {1} = {0} \ {1}`. -/
example : |(unif4.toOuterMeasure {0, 1}).toReal - (unif4.toOuterMeasure {0}).toReal| ≤
    (unif4.toOuterMeasure {1}).toReal :=
  PMF.abs_toReal_toOuterMeasure_sub_le_of_sdiff_eq unif4 (by ext x; fin_cases x <;> simp)

/-- There the bound is attained: both sides are `1/4`. -/
example : |(unif4.toOuterMeasure {0, 1}).toReal - (unif4.toOuterMeasure {0}).toReal| = 1 / 4 ∧
    (unif4.toOuterMeasure {1}).toReal = 1 / 4 := by
  simp only [← Finset.coe_insert, ← Finset.coe_singleton, toReal_toOuterMeasure_unif4,
    show (({0, 1} : Finset (Fin 4)).card = 2) from by decide,
    show (({0} : Finset (Fin 4)).card = 1) from by decide,
    show (({1} : Finset (Fin 4)).card = 1) from by decide]
  norm_num

/-- Without `W₀ \ Z = W₁ \ Z` the bound fails: `{0}` and `∅` differ by `1/4`, while `Z = ∅`. -/
example : ¬ |(unif4.toOuterMeasure {0}).toReal - (unif4.toOuterMeasure ∅).toReal| ≤
    (unif4.toOuterMeasure ∅).toReal := by
  simp only [← Finset.coe_singleton, ← Finset.coe_empty, toReal_toOuterMeasure_unif4,
    Finset.card_empty, show (({0} : Finset (Fin 4)).card = 1) from by decide]
  norm_num

/-- A null bad event: if `Pr[Z] = 0` and `W₀ \ Z = W₁ \ Z`, then `Pr[W₀] = Pr[W₁]`. -/
example {Ω : Type*} (μ : PMF Ω) {W₀ W₁ Z : Set Ω} (h : W₀ \ Z = W₁ \ Z)
    (hZ : μ.toOuterMeasure Z = 0) :
    (μ.toOuterMeasure W₀).toReal = (μ.toOuterMeasure W₁).toReal := by
  have hle := PMF.abs_toReal_toOuterMeasure_sub_le_of_sdiff_eq μ h
  rw [hZ, ENNReal.toReal_zero] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

/-- The first experiment outputs the coin. -/
def out₀ (ω : Fin 4) : Fin 4 := ω

/-- The second experiment outputs the coin, except `0` on the coin `3`. -/
def out₁ (ω : Fin 4) : Fin 4 := if ω = 3 then 0 else ω

/-- The first experiment outputs `3` with probability `1/4`. -/
private theorem toReal_map_out₀_singleton3 :
    ((unif4.map out₀).toOuterMeasure {3}).toReal = 1 / 4 := by
  have hid : out₀ = id := rfl
  rw [hid, PMF.map_id, ← Finset.coe_singleton, toReal_toOuterMeasure_unif4,
    show (({3} : Finset (Fin 4)).card = 1) from by decide]
  norm_num

/-- The second experiment never outputs `3`. -/
private theorem toReal_map_out₁_singleton3 :
    ((unif4.map out₁).toOuterMeasure {3}).toReal = 0 := by
  rw [PMF.toOuterMeasure_apply_singleton, PMF.map_apply, tsum_fintype, Fin.sum_univ_four]
  have e0 : (3 : Fin 4) ≠ out₁ 0 := by decide
  have e1 : (3 : Fin 4) ≠ out₁ 1 := by decide
  have e2 : (3 : Fin 4) ≠ out₁ 2 := by decide
  have e3 : (3 : Fin 4) ≠ out₁ 3 := by decide
  simp [e0, e1, e2, e3]

/-- The two experiments agree outside the bad event `{3}`, so the difference lemma applies to
every event of outcomes. -/
example (E : Set (Fin 4)) :
    |((unif4.map out₀).toOuterMeasure E).toReal - ((unif4.map out₁).toOuterMeasure E).toReal| ≤
      (unif4.toOuterMeasure {3}).toReal :=
  PMF.abs_toReal_toOuterMeasure_map_sub_le_of_eqOn_compl unif4
    (fun ω hω => by simp_all [out₀, out₁]) E

/-- For the event `{3}` the bound `1/4` is attained: the first experiment outputs `3` with
probability `1/4`, the second never does. -/
example : ((unif4.map out₀).toOuterMeasure {3}).toReal = 1 / 4 ∧
    ((unif4.map out₁).toOuterMeasure {3}).toReal = 0 ∧
    (unif4.toOuterMeasure {3}).toReal = 1 / 4 := by
  have h3 : (unif4.toOuterMeasure ({3} : Set (Fin 4))).toReal = 1 / 4 := by
    rw [← Finset.coe_singleton, toReal_toOuterMeasure_unif4,
      show (({3} : Finset (Fin 4)).card = 1) from by decide]
    norm_num
  exact ⟨toReal_map_out₀_singleton3, toReal_map_out₁_singleton3, h3⟩

/-- With the empty bad event the bound fails: the experiments differ on the coin `3`. -/
example : ¬ |((unif4.map out₀).toOuterMeasure {3}).toReal -
    ((unif4.map out₁).toOuterMeasure {3}).toReal| ≤ (unif4.toOuterMeasure ∅).toReal := by
  have hempty : (unif4.toOuterMeasure (∅ : Set (Fin 4))).toReal = 0 := by
    rw [← Finset.coe_empty, toReal_toOuterMeasure_unif4, Finset.card_empty]
    norm_num
  rw [toReal_map_out₀_singleton3, toReal_map_out₁_singleton3, hempty]
  norm_num

/-- Identical experiments: the empty bad event suffices, so every event has the same probability
in both. -/
example {Ω α : Type*} (μ : PMF Ω) (X : Ω → α) (E : Set α) :
    |((μ.map X).toOuterMeasure E).toReal - ((μ.map X).toOuterMeasure E).toReal| ≤
      (μ.toOuterMeasure ∅).toReal :=
  PMF.abs_toReal_toOuterMeasure_map_sub_le_of_eqOn_compl μ (fun _ _ => rfl) E

/-- The distribution giving `0` and `1` in `Fin 3` probability `1/2` each. -/
noncomputable def unif01 : PMF (Fin 3) :=
  (PMF.uniformFintype Bool).map fun b => if b then 1 else 0

/-- The distribution giving `0` and `2` in `Fin 3` probability `1/2` each. -/
noncomputable def unif02 : PMF (Fin 3) :=
  (PMF.uniformFintype Bool).map fun b => if b then 2 else 0

private theorem eqOn_unif01_unif02 : Set.EqOn unif01 unif02 ({1, 2} : Set (Fin 3))ᶜ := by
  intro z hz
  fin_cases z <;> simp_all [unif01, unif02, PMF.map_apply, tsum_fintype]

private theorem toOuterMeasure_unif01_bad : unif01.toOuterMeasure {1, 2} = 1 / 2 := by
  simp [unif01, PMF.toOuterMeasure_apply_fintype, Set.indicator, Fin.sum_univ_three,
    PMF.map_apply, tsum_fintype]

/-- The two distributions give `{1, 2}` the same probability, namely `1/2`. -/
example : unif02.toOuterMeasure {1, 2} = 1 / 2 := by
  rw [← PMF.toOuterMeasure_eq_of_eqOn_compl eqOn_unif01_unif02]
  exact toOuterMeasure_unif01_bad

/-- For the event `{1}` the two-distribution bound is attained: the probabilities are `1/2`
and `0`, and the common bad probability is `1/2`. -/
example : |(unif01.toOuterMeasure {1}).toReal - (unif02.toOuterMeasure {1}).toReal| ≤
      (unif01.toOuterMeasure {1, 2}).toReal ∧
    |(unif01.toOuterMeasure {1}).toReal - (unif02.toOuterMeasure {1}).toReal| = 1 / 2 ∧
    (unif01.toOuterMeasure {1, 2}).toReal = 1 / 2 := by
  have h₁ : unif01.toOuterMeasure {1} = 1 / 2 := by
    simp [unif01, PMF.toOuterMeasure_apply_fintype, Set.indicator, PMF.map_apply, tsum_fintype]
  have h₂ : unif02.toOuterMeasure {1} = 0 := by
    simp [unif02, PMF.toOuterMeasure_apply_fintype, Set.indicator, PMF.map_apply, tsum_fintype]
  refine ⟨PMF.abs_toReal_toOuterMeasure_sub_le_of_eqOn_compl eqOn_unif01_unif02 {1}, ?_, ?_⟩
  · rw [h₁, h₂]
    norm_num
  · rw [toOuterMeasure_unif01_bad]
    norm_num

/-- The outer measure of `{0, 1}` under `unif4` is finite, as for every set and every `PMF`. -/
example : unif4.toOuterMeasure {0, 1} ≠ ⊤ := PMF.toOuterMeasure_ne_top _ _

#print axioms PMF.toOuterMeasure_le_add_of_sdiff_eq
#print axioms PMF.abs_toReal_toOuterMeasure_sub_le_of_sdiff_eq
#print axioms PMF.abs_toReal_toOuterMeasure_map_sub_le_of_eqOn_compl
#print axioms PMF.toOuterMeasure_eq_of_eqOn_compl
#print axioms PMF.abs_toReal_toOuterMeasure_sub_le_of_eqOn_compl

end MathlibExtTest.Probability.ProbabilityMassFunction.DifferenceLemma
