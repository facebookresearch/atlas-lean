/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.StateVariancePartition
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Logic.Equiv.List
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Geometric-lifetime variance partition tests

These examples use
`WantedExt.Biology.StateVariancePartitionWanted.
variance_eq_individual_stochasticity_add_unobserved_heterogeneity`
for a chain with survival probability one half and unbounded path support. The
observable takes the group shift minus one on immediate death and the shift plus
one otherwise, so each group has variance one. One example has distinct
positive-weight group means and both variance components equal one. The other
has equal positive-weight means, within-group variance one, and a zero-weight
group with a different mean; it uses the theorem's final implication.

## Main results

* `DomainsTest.Biology.Ecology.StateVariancePartition.distinct_group_means`
  derives cohort variance two and between-group variance one.
* `DomainsTest.Biology.Ecology.StateVariancePartition.equal_positive_group_means`
  derives cohort variance one and between-group variance zero.

## References

* S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
  "Interacting effects of unobserved heterogeneity and individual stochasticity in
  the life history of the southern fulmar", Journal of Animal Ecology (2018),
  Eqs. (11)–(12) and (14). https://doi.org/10.1111/1365-2656.12752.
-/

namespace DomainsTest.Biology.Ecology.StateVariancePartition

open WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted (pathWeight)
open MathlibExt.Probability.FiniteConditioning (cellMean cellVar)

private noncomputable def chain : Matrix Unit Unit ℝ := (1 / 2 : ℝ) • 1

private noncomputable def mixing : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

private def outcome (s : Fin 3 → ℝ) (k : Fin 3) (_ : Unit) (l : List Unit) : ℝ :=
  if l = [] then s k - 1 else s k + 1

private theorem weight_formula (j : Unit) (l : List Unit) :
    pathWeight chain j l = (1 / 2 : ℝ) ^ l.length / 2 := by
  induction l generalizing j with
  | nil => norm_num [pathWeight, chain, Matrix.one_apply]
  | cons x l ih =>
    simp only [pathWeight, ih, List.length_cons, pow_succ]
    simp [chain]
    ring

private theorem weight_sum (j : Unit) : HasSum (pathWeight chain j) 1 := by
  have hn : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n / 2) 1 := by
    convert (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).div_const 2 using 1
    norm_num
  apply (Equiv.listUniqueEquiv Unit).symm.hasSum_iff.mp
  simpa only [Function.comp_def, weight_formula, Equiv.listUniqueEquiv_symm_apply,
    List.length_replicate] using hn

private theorem two_value_sum (j : Unit) (c₀ c₁ : ℝ) :
    HasSum (fun l : List Unit => pathWeight chain j l * if l = [] then c₀ else c₁)
      ((c₀ + c₁) / 2) := by
  have h := ((weight_sum j).mul_right c₁).add (hasSum_ite_eq ([] : List Unit)
    ((c₀ - c₁) / 2))
  convert h using 1
  · funext l
    by_cases hl : l = []
    · subst l
      norm_num [weight_formula]
      ring
    · simp [hl]
  · ring

private theorem chain_radius :
    spectralRadius ℂ (chain.map (algebraMap ℝ ℂ)) < 1 := by
  let _ : NormedRing (Matrix Unit Unit ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix Unit Unit ℂ) := Matrix.linftyOpNormedAlgebra
  apply spectralRadius_lt_of_forall_quasispectrum_lt
  intro z hz
  rw [quasispectrum_eq_spectrum_union_zero, chain, Matrix.spectrum_smul_one] at hz
  rcases hz with hz | hz
  · have hz' : z = (1 / 2 : ℝ) := Set.mem_singleton_iff.mp hz
    rw [hz']
    norm_num [← Complex.ofReal_div, Complex.nnNorm_real]
  · have hz' : z = 0 := Set.mem_singleton_iff.mp hz
    simp [hz']

open WantedExt.Biology.StateVariancePartitionWanted in
private theorem geometric_partition (s : Fin 3 → ℝ) :
    let m := ∑ k, mixing k * s k
    (∑ k, mixing k * ∑' l : List Unit,
      pathWeight chain () l * (outcome s k () l - m) ^ 2) =
      1 + ∑ k, mixing k * (s k - m) ^ 2 ∧
    (∀ c : ℝ, (∀ k, 0 < mixing k → s k = c) →
      (∑ k, mixing k * (s k - m) ^ 2) = 0) := by
  have hπ0 : ∀ k, 0 ≤ mixing k := by intro k; fin_cases k <;> norm_num [mixing]
  have hπsum : ∑ k, mixing k = 1 := by norm_num [mixing, Fin.sum_univ_succ]
  have hfirst (k : Fin 3) (j : Unit) :
      Summable (fun l => pathWeight chain j l * outcome s k j l) :=
    (two_value_sum j (s k - 1) (s k + 1)).summable
  have hsecond (k : Fin 3) (j : Unit) :
      Summable (fun l => pathWeight chain j l * (outcome s k j l) ^ 2) := by
    convert (two_value_sum j ((s k - 1) ^ 2) ((s k + 1) ^ 2)).summable using 1
    funext l
    simp only [outcome]
    split <;> rfl
  have hμ (k : Fin 3) : (∑ j : Unit, (1 : ℝ) *
      ∑' l : List Unit, pathWeight chain j l * outcome s k j l) = s k := by
    have h := (two_value_sum () (s k - 1) (s k + 1)).tsum_eq
    simp only [Fintype.sum_unique, one_mul]
    change (∑' l : List Unit, pathWeight chain () l *
      if l = [] then s k - 1 else s k + 1) = s k
    rw [h]
    ring
  have hv (k : Fin 3) : (∑ j : Unit, (1 : ℝ) *
      ∑' l : List Unit, pathWeight chain j l * (outcome s k j l - s k) ^ 2) = 1 := by
    simp only [Fintype.sum_unique, one_mul]
    have he : (fun l => pathWeight chain () l * (outcome s k () l - s k) ^ 2) =
        pathWeight chain () := by
      funext l
      simp only [outcome]
      split <;> ring
    rw [he, (weight_sum ()).tsum_eq]
  have h :=
    variance_eq_individual_stochasticity_add_unobserved_heterogeneity
      mixing (fun _ _ => 1) (fun _ => chain) (outcome s) hπ0 hπsum
      (by intros; norm_num) (by intros; simp)
      (by intros; norm_num [chain, Matrix.one_apply])
      (by intros; norm_num [chain, Matrix.one_apply]) (fun _ => chain_radius)
      hfirst hsecond
  dsimp only at h ⊢
  simp only [hμ, hv] at h
  simp only [cellMean, cellVar,
    MathlibExt.Probability.FiniteConditioning.cellMass, Finset.filter_true,
    hπsum, div_one, mul_one, one_mul, Fintype.sum_unique] at h
  exact ⟨h.1, h.2.2.2.2⟩

/-- `DomainsTest.Biology.Ecology.StateVariancePartition.distinct_group_means`
computes the variance components for two distinct positive-weight means. -/
public theorem distinct_group_means :
    (∑ k : Fin 3, (![1 / 2, 1 / 2, 0] k : ℝ) * ∑' l : List Unit,
      pathWeight ((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)) () l *
        ((if l = [] then (![0, 2, 9] k : ℝ) - 1 else (![0, 2, 9] k : ℝ) + 1) - 1) ^ 2) =
      2 ∧ (∑ k : Fin 3, (![1 / 2, 1 / 2, 0] k : ℝ) * ((![0, 2, 9] k : ℝ) - 1) ^ 2) =
        1 := by
  change (∑ k : Fin 3, mixing k * ∑' l : List Unit,
    pathWeight chain () l * (outcome ![0, 2, 9] k () l - 1) ^ 2) = 2 ∧
    (∑ k : Fin 3, mixing k * ((![0, 2, 9] k : ℝ) - 1) ^ 2) = 1
  have h := (geometric_partition ![0, 2, 9]).1
  norm_num [mixing, Fin.sum_univ_succ] at h ⊢
  exact h

/-- `DomainsTest.Biology.Ecology.StateVariancePartition.equal_positive_group_means`
uses equal positive-weight means while a zero-weight group has a different mean. -/
public theorem equal_positive_group_means :
    (∑ k : Fin 3, (![1 / 2, 1 / 2, 0] k : ℝ) * ∑' l : List Unit,
      pathWeight ((1 / 2 : ℝ) • (1 : Matrix Unit Unit ℝ)) () l *
        (if l = [] then (![0, 0, 9] k : ℝ) - 1 else (![0, 0, 9] k : ℝ) + 1) ^ 2) = 1 ∧
    (∑ k : Fin 3, (![1 / 2, 1 / 2, 0] k : ℝ) * (![0, 0, 9] k : ℝ) ^ 2) = 0 := by
  change (∑ k : Fin 3, mixing k * ∑' l : List Unit,
    pathWeight chain () l * (outcome ![0, 0, 9] k () l) ^ 2) = 1 ∧
    (∑ k : Fin 3, mixing k * (![0, 0, 9] k : ℝ) ^ 2) = 0
  have h := geometric_partition ![0, 0, 9]
  have hz := h.2 0 (by
    intro k hk
    fin_cases k
    · norm_num
    · norm_num
    · norm_num [mixing] at hk)
  have hv := h.1
  norm_num [mixing, Fin.sum_univ_succ] at hv hz ⊢
  exact hv

end DomainsTest.Biology.Ecology.StateVariancePartition
