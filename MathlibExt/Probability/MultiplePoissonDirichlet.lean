/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Dirichlet
public import MathlibExt.Probability.PoissonDirichlet

/-!
# The multiple Poisson–Dirichlet law

For parameters `θ_1, …, θ_k > 0`, the **multiple Poisson–Dirichlet law** `PD(θ_1, …, θ_k)`
(Strahov 2026, §4) is the law of the family `x = (x^{(1)}, …, x^{(k)})` of sequences
`x^{(l)} = δ_l y^{(l)}`, where `δ = (δ_1, …, δ_k)` has the Dirichlet law `Dir(θ_1, …, θ_k)`
(`dirichletMeasure`) and `y^{(1)}, …, y^{(k)}` are independent sequences with the Poisson–Dirichlet
laws `PD(θ_1), …, PD(θ_k)` (`pdMeasure`), independent of `δ`. So `x^{(l)}` is a decreasing
sequence of nonnegative numbers with sum `δ_l`, and the `k` sums add up to one: in population
genetics, the ranked frequencies of the alleles of each of `k` classes of mutations
(Strahov 2026, Proposition 4.1). For `k = 1` it is `PD(θ_1)`.

`dirichletMeasure` is indexed by `Fin (n + 1)`; here `n = k - 1` and the indices are transported
to `Fin k` along `finCongr`.

## Main definitions

* `multiplePDMeasure θ hθ`: the multiple Poisson–Dirichlet law on `Fin k → ℕ → ℝ`.

## Main results

* `isProbabilityMeasure_multiplePDMeasure`: it is a probability measure.
* `ae_multiplePDMeasure`: almost every family under it has nonnegative entries, decreasing in
  each class.

## References

* E. Strahov, *A refinement of the Ewens sampling formula*, Adv. in Appl. Math. 175 (2026),
  103043; arXiv:2403.05077v3, §4.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {k : ℕ} [NeZero k]

/-- The indices `Fin (k - 1 + 1)` of the Dirichlet law on `k` coordinates, identified with
`Fin k`. -/
def dirichletIndexEquiv (k : ℕ) [NeZero k] : Fin (k - 1 + 1) ≃ Fin k :=
  finCongr (Nat.sub_one_add_one (NeZero.ne k))

/-- The **multiple Poisson–Dirichlet law** `PD(θ_1, …, θ_k)` (Strahov 2026, §4), for
`θ_1, …, θ_k > 0`: the law of the family `x l j = δ_l * y^{(l)}_j` (class `l`, rank `j`, ranks
from `0`), where `δ` has the Dirichlet law `Dir(θ_1, …, θ_k)` and the sequences `y^{(l)}` have the
Poisson–Dirichlet laws `PD(θ_l)`, all independent. -/
noncomputable def multiplePDMeasure (θ : Fin k → ℝ) (hθ : ∀ l, 0 < θ l) :
    Measure (Fin k → ℕ → ℝ) :=
  ((dirichletMeasure (θ ∘ dirichletIndexEquiv k)).prod
      (Measure.pi fun l => pdMeasure (θ l) (hθ l))).map
    fun p l j => p.1 ((dirichletIndexEquiv k).symm l) * p.2 l j

-- The family of the multiple Poisson–Dirichlet law depends measurably on `δ` and the `y^{(l)}`.
theorem measurable_multiplePDMap :
    Measurable fun (p : (Fin (k - 1 + 1) → ℝ) × (Fin k → ℕ → ℝ)) (l : Fin k) (j : ℕ) =>
      p.1 ((dirichletIndexEquiv k).symm l) * p.2 l j := by
  refine measurable_pi_iff.mpr fun l => measurable_pi_iff.mpr fun j => ?_
  exact ((measurable_pi_apply _).comp measurable_fst).mul
    ((measurable_pi_apply j).comp ((measurable_pi_apply l).comp measurable_snd))

/-- The multiple Poisson–Dirichlet law is a probability measure. -/
instance isProbabilityMeasure_multiplePDMeasure (θ : Fin k → ℝ) (hθ : ∀ l, 0 < θ l) :
    IsProbabilityMeasure (multiplePDMeasure θ hθ) := by
  have := isProbabilityMeasure_dirichletMeasure (α := θ ∘ dirichletIndexEquiv k)
    fun i => hθ _
  exact (Measure.isProbabilityMeasure_map_iff measurable_multiplePDMap.aemeasurable).2
    inferInstance

/-- **Almost every family under the multiple Poisson–Dirichlet law has nonnegative entries,
decreasing in each class.** -/
theorem ae_multiplePDMeasure (θ : Fin k → ℝ) (hθ : ∀ l, 0 < θ l) :
    ∀ᵐ x ∂multiplePDMeasure θ hθ, ∀ l, Antitone (x l) ∧ ∀ j, 0 ≤ x l j := by
  have hS : MeasurableSet {x : Fin k → ℕ → ℝ | ∀ l, Antitone (x l) ∧ ∀ j, 0 ≤ x l j} := by
    have : {x : Fin k → ℕ → ℝ | ∀ l, Antitone (x l) ∧ ∀ j, 0 ≤ x l j} =
        ⋂ l, ((⋂ j, {x : Fin k → ℕ → ℝ | x l (j + 1) ≤ x l j}) ∩
          ⋂ j, {x : Fin k → ℕ → ℝ | 0 ≤ x l j}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      exact forall_congr' fun l => and_congr_left'
        ⟨fun h j => h (Nat.le_succ j), antitone_nat_of_succ_le⟩
    rw [this]
    refine MeasurableSet.iInter fun l => (MeasurableSet.iInter fun j => ?_).inter
      (MeasurableSet.iInter fun j => ?_)
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · exact measurableSet_le measurable_const (by fun_prop)
  rw [multiplePDMeasure, ae_map_iff measurable_multiplePDMap.aemeasurable hS]
  have hD : ∀ᵐ p ∂(dirichletMeasure (θ ∘ dirichletIndexEquiv k)).prod
      (Measure.pi fun l => pdMeasure (θ l) (hθ l)), ∀ i, 0 < p.1 i :=
    (Measure.quasiMeasurePreserving_fst.ae
      (ae_dirichletMeasure (θ ∘ dirichletIndexEquiv k))).mono fun p hp => hp.1
  have hP : ∀ᵐ p ∂(dirichletMeasure (θ ∘ dirichletIndexEquiv k)).prod
      (Measure.pi fun l => pdMeasure (θ l) (hθ l)), ∀ l, Antitone (p.2 l) ∧ ∀ j, 0 ≤ p.2 l j := by
    refine Measure.quasiMeasurePreserving_snd.ae
      (p := fun y : Fin k → ℕ → ℝ => ∀ l, Antitone (y l) ∧ ∀ j, 0 ≤ y l j) ?_
    rw [ae_all_iff]
    intro l
    have h := (Measure.tendsto_eval_ae_ae (i := l)
      (μ := fun l => pdMeasure (θ l) (hθ l))).eventually (p := fun y : ℕ → ℝ =>
        Antitone y ∧ ∀ j, 0 ≤ y j)
      ((ae_pdMeasure (θ l) (hθ l)).mono fun y hy => ⟨hy.1, hy.2.1⟩)
    exact h
  filter_upwards [hD, hP] with p hD hP l
  refine ⟨fun i j hij => mul_le_mul_of_nonneg_left ((hP l).1 hij) (hD _).le, fun j =>
    mul_nonneg (hD _).le ((hP l).2 j)⟩

end ProbabilityTheory
