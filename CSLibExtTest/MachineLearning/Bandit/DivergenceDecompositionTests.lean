/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.DivergenceDecomposition
public import CSLibExtTest.MachineLearning.Bandit.CanonicalModelTests

/-!
# Tests for the divergence decomposition for stochastic bandits

The fixtures of the canonical bandit model tests: the bandit `diracBandit c` whose arm `i` always
pays `c i`, and the policy `constPolicy a` that always pulls arm `a`. Under `constPolicy a`, round
`t + 1` chooses arm `i` with probability `1` if `i = a` and `0` otherwise. For the two-armed
bandits `ν = diracBandit ![0, 0]` and `ν' = diracBandit ![0, 1]`, the reward laws of arm `0` agree,
and those of arm `1` are the point masses at `0` and `1`, at relative entropy `∞`. The
decomposition then gives:
* relative entropy `0` between the canonical laws under `constPolicy 0`, which never pulls arm `1`:
  the term of arm `1` is `0 · ∞ = 0`;
* relative entropy `∞` under `constPolicy 1` for `n ≥ 1` rounds;
* the expected pull count `n` of the pulled arm, by the second conjunct.
-/

namespace CSLibExtTest.MachineLearning.Bandit.DivergenceDecompositionTests

open MeasureTheory ProbabilityTheory InformationTheory Finset Cslib.MachineLearning.Bandit
open CSLibExtTest.MachineLearning.Bandit
open scoped ENNReal

/-- The decomposition for any two bandits, any policy and any horizon. -/
example {k : ℕ} (ν ν' : StochasticBandit k) (π : Policy k) (n : ℕ) :
    klDiv (canonicalLaw ν π n) (canonicalLaw ν' π n) =
      ∑ i, (∑ t : Fin n, canonicalLaw ν π n {h | (h t).1 = i}) * klDiv (ν.law i) (ν'.law i) :=
  (klDiv_canonicalLaw_eq_sum ν ν' π n).1

/-- The point masses at `0` and `1` are at relative entropy `∞`: the first charges `{0}`, which
the second does not. -/
theorem klDiv_dirac_zero_one : klDiv (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = ∞ := by
  refine klDiv_of_not_ac fun h ↦ ?_
  have h0 := h (s := {0}) (by simp)
  simp at h0

-- Public, for the tests of the Lai–Robbins lower bound.
/-- Under the policy that always pulls arm `a`, round `t + 1` chooses arm `i` with probability `1`
if `i = a` and `0` otherwise. -/
public theorem canonicalLaw_constPolicy_apply {k n : ℕ} (ν : StochasticBandit k) (a i : Fin k)
    (t : Fin n) :
    canonicalLaw ν (constPolicy a) n {h | (h t).1 = i} = if i = a then 1 else 0 := by
  have hi : MeasurableSet {p : History k t × Fin k | p.2 = i} :=
    measurable_snd (measurableSet_singleton i)
  rw [show {h : History k n | (h t).1 = i} =
      (fun h ↦ (Fin.take t t.isLt.le h, (h t).1)) ⁻¹' {p | p.2 = i} from rfl,
    ← Measure.map_apply (History.measurable_take_action t) hi, map_take_action_canonicalLaw]
  simp only [constPolicy]
  rw [Measure.compProd_const,
    show {p : History k t × Fin k | p.2 = i} = Set.univ ×ˢ {i} by ext; simp, Measure.prod_prod]
  by_cases hia : i = a <;> simp [hia, Ne.symm]

/-- Arm `1` pays `0` under `ν` and `1` under `ν'`. The policy that always pulls arm `0` never pulls
it, so the term `0 · ∞` of arm `1` is `0`, and the two canonical laws are at relative entropy
`0`. -/
example (n : ℕ) :
    klDiv (canonicalLaw (diracBandit ![0, 0]) (constPolicy 0) n)
      (canonicalLaw (diracBandit ![0, 1]) (constPolicy 0) n) = 0 := by
  rw [(klDiv_canonicalLaw_eq_sum _ _ _ n).1, Fin.sum_univ_two]
  simp [canonicalLaw_constPolicy_apply, diracBandit, klDiv_dirac_zero_one]

/-- The policy that always pulls arm `1` pulls it `n ≥ 1` times, so the two canonical laws are at
relative entropy `n · ∞ = ∞`. -/
example (n : ℕ) (hn : 1 ≤ n) :
    klDiv (canonicalLaw (diracBandit ![0, 0]) (constPolicy 1) n)
      (canonicalLaw (diracBandit ![0, 1]) (constPolicy 1) n) = ∞ := by
  have hn' : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [(klDiv_canonicalLaw_eq_sum _ _ _ n).1, Fin.sum_univ_two]
  simp [canonicalLaw_constPolicy_apply, diracBandit, klDiv_dirac_zero_one, hn']

/-- The second conjunct: the expected pull count of the arm a constant policy pulls is `n`. -/
example (n : ℕ) :
    ∫⁻ h, (pullCount 0 h : ℝ≥0∞) ∂canonicalLaw (diracBandit ![0, 1]) (constPolicy 0) n = n := by
  rw [← (klDiv_canonicalLaw_eq_sum _ (diracBandit ![0, 1]) _ n).2 0]
  simp [canonicalLaw_constPolicy_apply]

end CSLibExtTest.MachineLearning.Bandit.DivergenceDecompositionTests
