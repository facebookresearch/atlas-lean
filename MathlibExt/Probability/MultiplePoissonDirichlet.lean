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

For `k ≥ 1` and parameters `θ_1, …, θ_k > 0`, the **multiple Poisson–Dirichlet law**
`PD(θ_1, …, θ_k)` (Strahov 2026, §4) is the law of the family `x = (x^{(1)}, …, x^{(k)})` of
sequences `x^{(l)} = δ_l y^{(l)}`, where `δ = (δ_1, …, δ_k)` has the Dirichlet law
`Dir(θ_1, …, θ_k)` (`dirichletMeasure`) and `y^{(1)}, …, y^{(k)}` are independent sequences with
the Poisson–Dirichlet laws `PD(θ_1), …, PD(θ_k)` (`pdMeasure`), independent of `δ`. Almost surely
`x^{(l)}` is a decreasing sequence of nonnegative numbers with sum `δ_l`, and all the entries sum
to one (`ae_multiplePDMeasure`): in population genetics, the ranked frequencies of the alleles of
each of `k` classes of mutations (Strahov 2026, Proposition 4.1). For `k = 1` it is `PD(θ_1)`.

`dirichletMeasure` is indexed by `Fin (n + 1)`; here `n = k - 1` and the indices are transported
to `Fin k` along `finCongr`.

## Main definitions

* `multiplePDMeasure θ hθ`: the multiple Poisson–Dirichlet law on `Fin k → ℕ → ℝ`.

## Main results

* `isProbabilityMeasure_multiplePDMeasure`: it is a probability measure.
* `ae_multiplePDMeasure`: almost every family under it has nonnegative entries, decreasing in
  each class, which sum to one.

## References

* E. Strahov, *A refinement of the Ewens sampling formula*, Adv. in Appl. Math. 175 (2026),
  103043; arXiv:2403.05077v3, §4.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace ProbabilityTheory

variable {k : ℕ} [NeZero k]

/-- For `k ≥ 1`, the indices `Fin (k - 1 + 1)` of the Dirichlet law on `k` coordinates, identified
with `Fin k`. -/
def dirichletIndexEquiv (k : ℕ) [NeZero k] : Fin (k - 1 + 1) ≃ Fin k :=
  finCongr (Nat.sub_one_add_one (NeZero.ne k))

/-- **The multiple Poisson–Dirichlet law** `PD(θ_1, …, θ_k)` (Strahov 2026, §4), for `k ≥ 1` and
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

/-- The multiple Poisson–Dirichlet law is a probability measure, for `k ≥ 1` and
`θ_1, …, θ_k > 0`. -/
instance isProbabilityMeasure_multiplePDMeasure (θ : Fin k → ℝ) (hθ : ∀ l, 0 < θ l) :
    IsProbabilityMeasure (multiplePDMeasure θ hθ) := by
  have := isProbabilityMeasure_dirichletMeasure (α := θ ∘ dirichletIndexEquiv k)
    fun i => hθ _
  exact (Measure.isProbabilityMeasure_map_iff measurable_multiplePDMap.aemeasurable).2
    inferInstance

omit [NeZero k] in
-- Nonnegative entries whose partial sums `∑_l ∑_{j < m} x l j` tend to `1` sum to `1`.
private lemma hasSum_of_tendsto_partialSums {x : Fin k → ℕ → ℝ} (h0 : ∀ l j, 0 ≤ x l j)
    (h : Tendsto (fun m => ∑ l, ∑ j ∈ Finset.range m, x l j) atTop (𝓝 1)) :
    HasSum (fun p : Fin k × ℕ => x p.1 p.2) 1 := by
  have hmono : Monotone fun m => ∑ l, ∑ j ∈ Finset.range m, x l j := fun m m' hm =>
    Finset.sum_le_sum fun l _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm)
      fun j _ _ => h0 l j
  have hs : ∀ l, Summable (x l) := fun l => summable_of_sum_range_le (h0 l) fun m =>
    (Finset.single_le_sum (f := fun l => ∑ j ∈ Finset.range m, x l j)
      (fun l _ => Finset.sum_nonneg fun j _ => h0 l j) (Finset.mem_univ l)).trans
        (hmono.ge_of_tendsto h m)
  have hsum : ∑ l, ∑' j, x l j = 1 :=
    tendsto_nhds_unique (tendsto_finsetSum _ fun l _ => (hs l).hasSum.tendsto_sum_nat) h
  have hfib : ∀ l, HasSum (fun p : Fin k × ℕ => if p.1 = l then x l p.2 else 0) (∑' j, x l j) := by
    intro l
    have hinj : Function.Injective fun j : ℕ => (l, j) := fun a b hab => (Prod.mk.inj hab).2
    refine (hinj.hasSum_iff fun p hp => ?_).mp ?_
    · rw [ite_eq_right_iff]
      intro hpl
      exact absurd ⟨p.2, by rw [← hpl]⟩ hp
    · simpa [Function.comp_def] using (hs l).hasSum
  rw [← hsum]
  convert hasSum_sum (s := Finset.univ) fun l _ => hfib l using 1
  funext p
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- **Almost every family under the multiple Poisson–Dirichlet law is a family of ranked
frequencies**: for `k ≥ 1` and `θ_1, …, θ_k > 0`, almost surely its entries are nonnegative,
decreasing in each class, and sum to one over the classes and the ranks. -/
theorem ae_multiplePDMeasure (θ : Fin k → ℝ) (hθ : ∀ l, 0 < θ l) :
    ∀ᵐ x ∂multiplePDMeasure θ hθ, (∀ l, Antitone (x l) ∧ ∀ j, 0 ≤ x l j) ∧
      HasSum (fun p : Fin k × ℕ => x p.1 p.2) 1 := by
  have hS : MeasurableSet {x : Fin k → ℕ → ℝ | (∀ l, Antitone (x l) ∧ ∀ j, 0 ≤ x l j) ∧
      Tendsto (fun m => ∑ l, ∑ j ∈ Finset.range m, x l j) atTop (𝓝 1)} := by
    have : {x : Fin k → ℕ → ℝ | (∀ l, Antitone (x l) ∧ ∀ j, 0 ≤ x l j) ∧
        Tendsto (fun m => ∑ l, ∑ j ∈ Finset.range m, x l j) atTop (𝓝 1)} =
        (⋂ l, ((⋂ j, {x : Fin k → ℕ → ℝ | x l (j + 1) ≤ x l j}) ∩
          ⋂ j, {x : Fin k → ℕ → ℝ | 0 ≤ x l j})) ∩
        {x | Tendsto (fun m => ∑ l, ∑ j ∈ Finset.range m, x l j) atTop (𝓝 1)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff]
      exact and_congr_left' (forall_congr' fun l => and_congr_left'
        ⟨fun h j => h (Nat.le_succ j), antitone_nat_of_succ_le⟩)
    rw [this]
    refine (MeasurableSet.iInter fun l => (MeasurableSet.iInter fun j => ?_).inter
      (MeasurableSet.iInter fun j => ?_)).inter (measurableSet_tendsto _ fun m => ?_)
    · exact measurableSet_le (by fun_prop) (by fun_prop)
    · exact measurableSet_le measurable_const (by fun_prop)
    · exact Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun j _ => by fun_prop
  have hD : ∀ᵐ p ∂(dirichletMeasure (θ ∘ dirichletIndexEquiv k)).prod
      (Measure.pi fun l => pdMeasure (θ l) (hθ l)), (∀ i, 0 < p.1 i) ∧ ∑ i, p.1 i = 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_dirichletMeasure (θ ∘ dirichletIndexEquiv k))
  have hP : ∀ᵐ p ∂(dirichletMeasure (θ ∘ dirichletIndexEquiv k)).prod
      (Measure.pi fun l => pdMeasure (θ l) (hθ l)),
      ∀ l, Antitone (p.2 l) ∧ (∀ j, 0 ≤ p.2 l j) ∧ HasSum (p.2 l) 1 := by
    refine Measure.quasiMeasurePreserving_snd.ae
      (p := fun y : Fin k → ℕ → ℝ => ∀ l, Antitone (y l) ∧ (∀ j, 0 ≤ y l j) ∧ HasSum (y l) 1) ?_
    rw [ae_all_iff]
    intro l
    have h := (Measure.tendsto_eval_ae_ae (i := l)
      (μ := fun l => pdMeasure (θ l) (hθ l))).eventually (p := fun y : ℕ → ℝ =>
        Antitone y ∧ (∀ j, 0 ≤ y j) ∧ HasSum y 1) (ae_pdMeasure (θ l) (hθ l))
    exact h
  have hpre : ∀ᵐ x ∂multiplePDMeasure θ hθ, (∀ l, Antitone (x l) ∧ ∀ j, 0 ≤ x l j) ∧
      Tendsto (fun m => ∑ l, ∑ j ∈ Finset.range m, x l j) atTop (𝓝 1) := by
    rw [multiplePDMeasure, ae_map_iff measurable_multiplePDMap.aemeasurable hS]
    filter_upwards [hD, hP] with p hD hP
    refine ⟨fun l => ⟨fun i j hij => mul_le_mul_of_nonneg_left ((hP l).1 hij) (hD.1 _).le,
      fun j => mul_nonneg (hD.1 _).le ((hP l).2.1 j)⟩, ?_⟩
    have hδ : ∑ l, p.1 ((dirichletIndexEquiv k).symm l) = 1 :=
      ((dirichletIndexEquiv k).symm.sum_comp p.1).trans hD.2
    rw [← hδ]
    refine tendsto_finsetSum _ fun l _ => ?_
    simpa using ((hP l).2.2.mul_left (p.1 ((dirichletIndexEquiv k).symm l))).tendsto_sum_nat
  filter_upwards [hpre] with x hx
  exact ⟨hx.1, hasSum_of_tendsto_partialSums (fun l j => (hx.1 l).2 j) hx.2⟩

end ProbabilityTheory
