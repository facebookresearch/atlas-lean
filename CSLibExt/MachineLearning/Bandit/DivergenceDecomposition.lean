/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.CanonicalModel
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import MathlibExt.InformationTheory.ConditionalKLDivergence

/-!
# The divergence decomposition for stochastic bandits

For two stochastic `k`-armed bandits `ν = (P_1, …, P_k)` and `ν' = (P'_1, …, P'_k)` and a policy
`π`, the relative entropy between the canonical bandit models of `π` with `ν` and with `ν'` over
`n` rounds is the sum over the arms of the expected pull count of the arm under `ν` times the
relative entropy between the two reward laws of the arm, in `[0, ∞]`.

## Main statements

* `klDiv_canonicalLaw_eq_sum`: the divergence decomposition (Lattimore and Szepesvári,
  Lemma 15.1).

## Implementation notes

The proof is by induction on the number of rounds. The canonical law of `n + 1` rounds is the
image of `(canonicalLaw ν π n ⊗ₘ π.kernel n) ⊗ₘ ν.rewardKernel n` under appending a round to a
history; this map has a measurable inverse, so the data-processing inequality, applied to it and
to its inverse, keeps the relative entropy. The chain rule `klDiv_compProd_eq_add`, applied twice,
removes the reward kernels and then the policy's kernel, which is the same under both bandits.
The remaining conditional relative entropy of the reward kernels is the average of the relative
entropies `klDiv (ν.law a) (ν'.law a)` of the chosen arm `a`
(`InformationTheory.klDiv_compProd_eq_lintegral`), a finite sum over the arms. Summing over the
rounds, the probability that round `t + 1` chooses the arm `i` is computed with
`map_take_action_canonicalLaw`.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020,
  Lemma 15.1 (divergence decomposition), p. 198 of the author copy, on the canonical bandit model
  of Section 4.6.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped ENNReal

namespace Cslib.MachineLearning.Bandit

variable {k : ℕ}

/- Splitting off the last round of a history of `t + 1` rounds, the inverse of appending a round:
the history of the first `t` rounds, the arm and the reward of the last round. -/
private theorem measurable_splitLast (t : ℕ) :
    Measurable (fun h : History k (t + 1) ↦
      ((Fin.init h, (h (Fin.last t)).1), (h (Fin.last t)).2)) :=
  ((measurable_pi_iff.2 fun _ ↦ measurable_pi_apply _).prodMk
    (measurable_pi_apply _).fst).prodMk (measurable_pi_apply _).snd

/-- **Divergence decomposition for stochastic bandits.** Let `k` and `n` be natural numbers, let
`ν = (P_1, …, P_k)` and `ν' = (P'_1, …, P'_k)` be two stochastic `k`-armed bandits
(`StochasticBandit k`), whose reward laws `P_i = ν.law i` and `P'_i = ν'.law i` are probability
measures on `ℝ` with its Borel σ-algebra, and let `π` be a policy (`Policy k`). Let
`ℙ_{ν,π} = canonicalLaw ν π n` and `ℙ_{ν',π} = canonicalLaw ν' π n` be the canonical bandit models
of `π` with `ν` and with `ν'`: the laws of the history `(A_1, X_1, …, A_n, X_n)` of `n` rounds,
probability measures on `({1, …, k} × ℝ)^n` (`History k n`) with the product σ-algebra. For each
arm `i`, write `𝔼_{ν,π}[T_i(n)] = ∑_{t=1}^{n} ℙ_{ν,π}(A_t = i)` for the expected number of rounds in
which arm `i` is chosen. Then
`D(ℙ_{ν,π} ‖ ℙ_{ν',π}) = ∑_{i=1}^{k} 𝔼_{ν,π}[T_i(n)] D(P_i ‖ P'_i)`, an equality in `[0, ∞]`, where
`D` is the relative entropy of measures (`klDiv`) and `0 · ∞ = 0`; and, for each arm `i`,
`𝔼_{ν,π}[T_i(n)]` is the expectation `∫ T_i(n) dℙ_{ν,π}` of the pull count `T_i(n)`
(`pullCount i`), an integral in `[0, ∞]` (`lintegral`).

In the formal statement, arms and rounds are counted from `0`: the arm `i` is stored as `i - 1`,
and the coordinate `t : Fin n` of a history `h` holds round `t + 1`, so that
`ℙ_{ν,π}(A_{t+1} = i + 1)` is `canonicalLaw ν π n {h | (h t).1 = i}`.

The statement holds for every `k`; for `k = 0` there is no policy, since there is no probability
measure on the empty set of arms. -/
theorem klDiv_canonicalLaw_eq_sum (ν ν' : StochasticBandit k) (π : Policy k) (n : ℕ) :
    klDiv (canonicalLaw ν π n) (canonicalLaw ν' π n) =
        ∑ i, (∑ t : Fin n, canonicalLaw ν π n {h | (h t).1 = i}) * klDiv (ν.law i) (ν'.law i) ∧
      ∀ i, ∑ t : Fin n, canonicalLaw ν π n {h | (h t).1 = i} =
        ∫⁻ h, (pullCount i h : ℝ≥0∞) ∂canonicalLaw ν π n := by
  -- One round: the relative entropy of the canonical laws of `m + 1` rounds is that of `m` rounds
  -- plus the sum over the arms `i` of the probability that round `m + 1` chooses `i` times
  -- `klDiv (ν.law i) (ν'.law i)`.
  have hstep : ∀ m : ℕ, klDiv (canonicalLaw ν π (m + 1)) (canonicalLaw ν' π (m + 1)) =
      klDiv (canonicalLaw ν π m) (canonicalLaw ν' π m) +
        ∑ i, (canonicalLaw ν π m ⊗ₘ π.kernel m) {p | p.2 = i} * klDiv (ν.law i) (ν'.law i) := by
    intro m
    set f := fun p : (History k m × Fin k) × ℝ ↦
      (Fin.snoc p.1.1 (p.1.2, p.2) : History k (m + 1))
    set g := fun h : History k (m + 1) ↦
      ((Fin.init h, (h (Fin.last m)).1), (h (Fin.last m)).2)
    have hf : Measurable f := History.measurable_snoc m
    have hg : Measurable g := measurable_splitLast m
    have hgf : g ∘ f = id := by
      funext p
      simp [f, g]
    -- Appending a round keeps the relative entropy of two probability measures: data processing
    -- for the map and for its inverse.
    have hmap : ∀ (μ μ' : Measure ((History k m × Fin k) × ℝ)) [IsProbabilityMeasure μ]
        [IsProbabilityMeasure μ'], klDiv (μ.map f) (μ'.map f) = klDiv μ μ' := by
      intro μ μ' _ _
      refine le_antisymm (klDiv_map_le μ μ' hf) ?_
      have h := klDiv_map_le (μ.map f) (μ'.map f) hg
      rwa [Measure.map_map hg hf, Measure.map_map hg hf, hgf, Measure.map_id, Measure.map_id] at h
    rw [canonicalLaw_succ, canonicalLaw_succ, hmap]
    -- The chain rule, for the reward kernels and then for the common policy kernel.
    rw [klDiv_compProd_eq_add (canonicalLaw ν π m ⊗ₘ π.kernel m)
        (canonicalLaw ν' π m ⊗ₘ π.kernel m) (ν.rewardKernel m) (ν'.rewardKernel m),
      klDiv_compProd_eq_add (canonicalLaw ν π m) (canonicalLaw ν' π m) (π.kernel m) (π.kernel m),
      klDiv_self, add_zero]
    congr 1
    -- The conditional relative entropy of the reward kernels is a finite sum over the arms.
    rw [klDiv_compProd_eq_lintegral]
    simp only [StochasticBandit.rewardKernel_apply]
    rw [← lintegral_map (f := fun a ↦ klDiv (ν.law a) (ν'.law a)) (measurable_of_countable _)
      measurable_snd, lintegral_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm, Measure.map_apply measurable_snd (measurableSet_singleton i)]
    rfl
  -- Summing over the rounds `t < m`.
  have hsum : ∀ m : ℕ, klDiv (canonicalLaw ν π m) (canonicalLaw ν' π m) =
      ∑ t : Fin m, ∑ i, (canonicalLaw ν π t ⊗ₘ π.kernel t) {p | p.2 = i} *
        klDiv (ν.law i) (ν'.law i) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hstep, ih, Fin.sum_univ_castSucc]
      rfl
  have hs : ∀ (t : Fin n) (i : Fin k), MeasurableSet {h : History k n | (h t).1 = i} :=
    fun t i ↦ (measurable_pi_apply t).fst (measurableSet_singleton i)
  -- The probability that round `t + 1` chooses the arm `i`, by the law of the history before
  -- round `t + 1` and of its arm.
  have hcoef : ∀ (t : Fin n) (i : Fin k), (canonicalLaw ν π t ⊗ₘ π.kernel t) {p | p.2 = i} =
      canonicalLaw ν π n {h | (h t).1 = i} := by
    intro t i
    have hi : MeasurableSet {p : History k t × Fin k | p.2 = i} :=
      measurable_snd (measurableSet_singleton i)
    rw [← map_take_action_canonicalLaw ν π t,
      Measure.map_apply (History.measurable_take_action t) hi]
    rfl
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [hsum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [hcoef]
  · have hpull : ∀ h : History k n, (pullCount i h : ℝ≥0∞) =
        ∑ t : Fin n, {h : History k n | (h t).1 = i}.indicator 1 h := by
      intro h
      rw [pullCount_eq_sum]
      push_cast
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      by_cases ht : (h t).1 = i <;> simp [Set.indicator, ht]
    simp_rw [hpull]
    rw [lintegral_finsetSum _ fun t _ ↦ measurable_one.indicator (hs t i)]
    exact Finset.sum_congr rfl fun t _ ↦ (lintegral_indicator_one (hs t i)).symm

end Cslib.MachineLearning.Bandit
