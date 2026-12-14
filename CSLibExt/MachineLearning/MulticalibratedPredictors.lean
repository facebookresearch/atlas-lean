/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Multicalibrated predictors

A predictor `p : X → [0,1]` taking finitely many values is `α`-multicalibrated with respect to
a collection `C` of auditors `c : X → [-1,1]` when, for every auditor, the residuals on the
level sets of `p`, each weighted by the auditor, add up in absolute value to at most `α`: the
predictor is multiaccurate with respect to `C` on every level set at once, the errors of the
level sets being added.

The residual of one level is `levelResidual D p c v`, the expectation of
`c x * (y - v) * 1[p x = v]`. It vanishes at a value `p` does not take, so the sum over any
finite set of levels holding every value of `p` is the same (`sum_levelResidual_congr`), and
`Multicalibrated D p levels C α` is the resulting predicate.

Three comparisons the sources draw are proved here: a per-level bound relative to the mass of
the level implies the summed bound (`multicalibrated_of_relative`); the summed bound gives that
same relative bound on every level of mass at least `η`, and nothing below that
(`abs_levelResidual_le_of_multicalibrated`, `relative_le_of_multicalibrated`); and the largest
summand and the sum are within a factor of the number of levels (`le_sum_of_mem`,
`sum_le_card_nsmul`).

## References

* U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration: Calibration
  for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513.
* P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*, ITCS (2022),
  arXiv:2109.05389.
-/

@[expose] public section

open MeasureTheory

namespace Cslib.MachineLearning

variable {X : Type*} [MeasurableSpace X]

/-- **The residual of one level set.** For a law `D` on pairs of an individual and a binary
label, a predictor `p`, an auditor `c` and a level `v`, the expectation of
`c x * (y - v) * 1[p x = v]`: the residual on the level set of `v`, weighted by the auditor and
left unnormalized, so that it carries the mass of that level set.

Source: U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration:
Calibration for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513;
P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*, ITCS (2022),
arXiv:2109.05389. -/
noncomputable def levelResidual (D : Measure (X × Bool)) (p c : X → ℝ) (v : ℝ) : ℝ :=
  ∫ z : X × Bool, c z.1 * ((z.2.toNat : ℝ) - v) * (if p z.1 = v then 1 else 0) ∂D

/-- **Multicalibrated predictors.** A predictor `p : X → [0,1]`, all of whose values lie in the
finite set `levels`, is `α`-multicalibrated with respect to a collection `C` of auditors
`c : X → [-1,1]` when for every auditor the absolute level residuals add up to at most `α`.

A value `p` does not take contributes nothing (`levelResidual_eq_zero`), so the predicate does
not depend on which finite set holding the values of `p` is used
(`multicalibrated_congr`). Binary labels are `Bool`, with `false` and `true` read as the real
numbers zero and one, as in `multiaccuracyPredicate`. Lean gives a non-integrable weighted
residual the integral `0`.

Source: U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration:
Calibration for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513;
P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*, ITCS (2022),
arXiv:2109.05389. -/
def Multicalibrated (D : Measure (X × Bool)) (p : X → ℝ) (levels : Finset ℝ)
    (C : Set (X → ℝ)) (α : ℝ) : Prop :=
  ∀ c ∈ C, ∑ v ∈ levels, |levelResidual D p c v| ≤ α

/-- **A value the predictor does not take has residual zero.** The indicator of its level set
vanishes everywhere, so the integrand does.

Source: derived here. -/
theorem levelResidual_eq_zero {D : Measure (X × Bool)} {p c : X → ℝ} {v : ℝ}
    (hv : v ∉ Set.range p) : levelResidual D p c v = 0 := by
  have h : ∀ z : X × Bool, c z.1 * ((z.2.toNat : ℝ) - v) * (if p z.1 = v then 1 else 0) = 0 := by
    intro z
    have hne : p z.1 ≠ v := fun h => hv ⟨z.1, h⟩
    simp [hne]
  simp [levelResidual, h]

/-- **The sum of the absolute level residuals is the same over any adequate set of levels.**
Two finite sets that both hold every value of the predictor give the same sum, since a value
outside the range contributes zero.

Source: derived here. -/
theorem sum_levelResidual_congr {D : Measure (X × Bool)} {p c : X → ℝ}
    {levels levels' : Finset ℝ} (h : ∀ x, p x ∈ levels) (h' : ∀ x, p x ∈ levels') :
    ∑ v ∈ levels, |levelResidual D p c v| = ∑ v ∈ levels', |levelResidual D p c v| := by
  have key : ∀ s t : Finset ℝ, (∀ x, p x ∈ t) →
      ∑ v ∈ s, |levelResidual D p c v| = ∑ v ∈ s ∩ t, |levelResidual D p c v| := by
    intro s t ht
    refine (Finset.sum_subset Finset.inter_subset_left fun v hv hnot => ?_).symm
    have hrange : v ∉ Set.range p := by
      rintro ⟨x, rfl⟩
      exact hnot (Finset.mem_inter.2 ⟨hv, ht x⟩)
    simp [levelResidual_eq_zero hrange]
  rw [key levels levels' h', key levels' levels h, Finset.inter_comm]

/-- **Multicalibration does not depend on the set of levels.** The predicate at two finite sets
of levels, each holding every value of the predictor, is the same.

Source: derived here. -/
theorem multicalibrated_congr {D : Measure (X × Bool)} {p : X → ℝ} {levels levels' : Finset ℝ}
    {C : Set (X → ℝ)} {α : ℝ} (h : ∀ x, p x ∈ levels) (h' : ∀ x, p x ∈ levels') :
    Multicalibrated D p levels C α ↔ Multicalibrated D p levels' C α :=
  forall₂_congr fun c _ => by rw [sum_levelResidual_congr (c := c) h h']

/-- **The mass of a level set.** The probability that the predictor takes the value `v`.

Source: derived here. -/
noncomputable def levelMass (D : Measure (X × Bool)) (p : X → ℝ) (v : ℝ) : ℝ :=
  (D {z : X × Bool | p z.1 = v}).toReal

/-- **A relative per-level bound implies the summed bound.** If on every level the residual is
at most `α` times the mass of that level, which is the bound
`|E[c(x) (y - v) | p(x) = v]| ≤ α` written without dividing, and the masses of the levels add
up to one, then the predictor is `α`-multicalibrated.

Source: U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration:
Calibration for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513;
P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*, ITCS (2022),
arXiv:2109.05389. -/
theorem multicalibrated_of_relative {D : Measure (X × Bool)} {p : X → ℝ} {levels : Finset ℝ}
    {C : Set (X → ℝ)} {α : ℝ} (hmass : ∑ v ∈ levels, levelMass D p v = 1)
    (hrel : ∀ c ∈ C, ∀ v ∈ levels, |levelResidual D p c v| ≤ α * levelMass D p v) :
    Multicalibrated D p levels C α := by
  intro c hc
  calc ∑ v ∈ levels, |levelResidual D p c v|
      ≤ ∑ v ∈ levels, α * levelMass D p v := Finset.sum_le_sum (hrel c hc)
    _ = α := by rw [← Finset.mul_sum, hmass, mul_one]

/-- **The summed bound bounds each level residual.** Every summand of a sum of nonnegative
terms is at most the sum.

Source: derived here. -/
theorem abs_levelResidual_le_of_multicalibrated {D : Measure (X × Bool)} {p : X → ℝ}
    {levels : Finset ℝ} {C : Set (X → ℝ)} {α : ℝ} (h : Multicalibrated D p levels C α)
    {c : X → ℝ} (hc : c ∈ C) {v : ℝ} (hv : v ∈ levels) : |levelResidual D p c v| ≤ α := by
  refine le_trans ?_ (h c hc)
  exact Finset.single_le_sum (f := fun w => |levelResidual D p c w|)
    (fun _ _ => abs_nonneg _) hv

/-- **A relative bound above a mass cutoff.** On a level whose mass is at least `η > 0`, an
`α`-multicalibrated predictor has relative residual at most `α / η`. Below the cutoff nothing
follows: a level of mass `η` can have relative residual `1` and contribute only `η` to the sum.

Source: U. Hébert-Johnson, M. P. Kim, O. Reingold and G. N. Rothblum, *Multicalibration:
Calibration for the (Computationally-Identifiable) Masses*, ICML (2018), arXiv:1711.08513;
P. Gopalan, A. T. Kalai, O. Reingold, V. Sharan and U. Wieder, *Omnipredictors*, ITCS (2022),
arXiv:2109.05389. -/
theorem relative_le_of_multicalibrated {D : Measure (X × Bool)} {p : X → ℝ} {levels : Finset ℝ}
    {C : Set (X → ℝ)} {α η : ℝ} (h : Multicalibrated D p levels C α) {c : X → ℝ} (hc : c ∈ C)
    {v : ℝ} (hv : v ∈ levels) (hη : 0 < η) (hmass : η ≤ levelMass D p v) :
    |levelResidual D p c v| / levelMass D p v ≤ α / η := by
  have hres := abs_levelResidual_le_of_multicalibrated h hc hv
  have hmass0 : 0 < levelMass D p v := lt_of_lt_of_le hη hmass
  have hα : 0 ≤ α := le_trans (abs_nonneg _) hres
  calc |levelResidual D p c v| / levelMass D p v ≤ α / levelMass D p v := by
        gcongr
    _ ≤ α / η := by gcongr

/-- **The largest level residual is at most the sum.**

Source: derived here. -/
theorem le_sum_of_mem {D : Measure (X × Bool)} {p c : X → ℝ} {levels : Finset ℝ} {v : ℝ}
    (hv : v ∈ levels) : |levelResidual D p c v| ≤ ∑ w ∈ levels, |levelResidual D p c w| :=
  Finset.single_le_sum (f := fun w => |levelResidual D p c w|) (fun _ _ => abs_nonneg _) hv

/-- **The sum is at most the number of levels times the largest residual.** With the previous
lemma, the largest summand and the sum are within a factor of the number of levels.

Source: derived here. -/
theorem sum_le_card_nsmul {D : Measure (X × Bool)} {p c : X → ℝ} {levels : Finset ℝ} {m : ℝ}
    (hm : ∀ v ∈ levels, |levelResidual D p c v| ≤ m) :
    ∑ v ∈ levels, |levelResidual D p c v| ≤ levels.card • m :=
  Finset.sum_le_card_nsmul _ _ _ hm

end Cslib.MachineLearning
