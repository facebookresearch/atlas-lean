/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.ExternalKnockoffStatistics
import Mathlib.Tactic.Ring

/-! # The paired penalty in transfer knockoff regression

Coefficients indexed by `false` belong to the originals; coefficients
indexed by `true` belong to the knockoffs. Minimizer equivariance as a set
is separate from equivariance of a selected fit when minimizers are not unique.
The article fits a sparse GLM with tuned effective pair penalties; here the
loss is squared and tuning is not formalized.

Source: Li, Ren, Sabatti and Sesia, <https://doi.org/10.1007/s13571-022-00297-y>,
Section 2.4, Propositions 2.2–2.3.
-/

@[expose] public section

open Finset
open scoped BigOperators
open MathlibExt.Probability.Statistics.MultipleTesting.Knockoff

namespace Domains.Biology.StatisticalGenetics.KnockoffTransfer

variable {n p : ℕ}

/-- The target phenotype and the paired design columns. The Boolean index
labels an original column (`false`) or its knockoff (`true`).

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Sections 2.1 and 2.4. -/
structure PairedDesign (n p : ℕ) where
  y : Fin n → ℝ
  x : Fin p → Bool → Fin n → ℝ

/-- Simultaneous swap of the two design columns of each selected variable.
The phenotype is unchanged.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Section 2.4. -/
def swapDesign (S : Finset (Fin p)) (d : PairedDesign n p) : PairedDesign n p :=
  ⟨d.y, fun j k => d.x j (if j ∈ S then !k else k)⟩

/-- Exchange original/knockoff coefficients in exactly the swapped pairs.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Section 2.4. -/
def swapCoefficients (S : Finset (Fin p)) (b : Fin p → Bool → ℝ) : Fin p → Bool → ℝ :=
  fun j k => b j (if j ∈ S then !k else k)

/-- The coefficient swap is its own inverse.

Derived here by checking whether the pair belongs to the swapped set.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.2. -/
theorem swapCoefficients_twice (S : Finset (Fin p)) (b : Fin p → Bool → ℝ) :
    swapCoefficients S (swapCoefficients S b) = b := by
  funext j k
  by_cases hj : j ∈ S <;> cases k <;> simp [swapCoefficients, hj]

/-- The target-design prediction from both coefficients at each pair.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Section 2.4. -/
noncomputable def predict (d : PairedDesign n p) (b : Fin p → Bool → ℝ) (i : Fin n) : ℝ :=
  ∑ j, (d.x j false i * b j false + d.x j true i * b j true)

/-- Squared loss with a common `lam` and one shared weight per pair. The
article uses a sparse GLM with effective penalties `(1−γ)λ+γϕⱼ`; a fixed
positive effective penalty can be encoded here as `phi` with `lam = 1`.

Derived here as the squared-loss, fixed-penalty specialization; this does not
specify cross-validation or a general GLM fit.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Section 2.4, Proposition 2.2. -/
noncomputable def pairedLassoObjective (lam : ℝ) (phi : Fin p → ℝ) (d : PairedDesign n p)
    (b : Fin p → Bool → ℝ) : ℝ :=
  (∑ i, (d.y i - predict d b i) ^ 2) / 2 +
    lam * ∑ j, phi j * (|b j false| + |b j true|)

/-- The fitted value is unchanged when design columns and associated
coefficients are swapped together.

Derived here by reordering the two terms for every swapped pair.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.2. -/
theorem predict_swap (S : Finset (Fin p)) (d : PairedDesign n p) (b : Fin p → Bool → ℝ)
    (i : Fin n) : predict (swapDesign S d) (swapCoefficients S b) i = predict d b i := by
  unfold predict
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ S <;> simp [swapDesign, swapCoefficients, hj, add_comm]

/-- With the same prior weight on both coefficients in a pair, a simultaneous
swap of design and coefficients leaves the entire objective unchanged.

Derived here from prediction invariance and equality of the paired weights.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.2. -/
theorem pairedLassoObjective_swap (lam : ℝ) (phi : Fin p → ℝ) (S : Finset (Fin p))
    (d : PairedDesign n p) (b : Fin p → Bool → ℝ) :
    pairedLassoObjective lam phi (swapDesign S d) (swapCoefficients S b) =
      pairedLassoObjective lam phi d b := by
  have hPenalty : (∑ j, phi j * (|swapCoefficients S b j false| + |swapCoefficients S b j true|)) =
      ∑ j, phi j * (|b j false| + |b j true|) := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j ∈ S <;> simp [swapCoefficients, hj, add_comm]
  unfold pairedLassoObjective
  simp only [predict_swap, show (swapDesign S d).y = d.y from rfl, hPenalty]

/-- A minimizing fit for the paired squared-loss objective, with no uniqueness assumption.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.2. -/
def IsPairedFit (lam : ℝ) (phi : Fin p → ℝ) (d : PairedDesign n p)
    (b : Fin p → Bool → ℝ) : Prop := ∀ c, pairedLassoObjective lam phi d b ≤
      pairedLassoObjective lam phi d c

/-- Swapping a minimizing fit gives a minimizing fit for the swapped design.
This fact about minimizers does not justify an arbitrary tie-breaking rule.

Derived here using objective invariance and involutivity of the coefficient swap.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.2. -/
theorem IsPairedFit.swap {lam : ℝ} {phi : Fin p → ℝ} {d : PairedDesign n p}
    {b : Fin p → Bool → ℝ} (h : IsPairedFit lam phi d b) (S : Finset (Fin p)) :
    IsPairedFit lam phi (swapDesign S d) (swapCoefficients S b) := by
  intro c
  rw [pairedLassoObjective_swap]
  have eq := pairedLassoObjective_swap lam phi S d (swapCoefficients S c)
  rw [swapCoefficients_twice] at eq
  rw [eq]
  exact h _

/-- The coefficient contrast used for the target weighted lasso.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Propositions 2.2–2.3. -/
noncomputable def coefficientStatistic (b : Fin p → Bool → ℝ) : Fin p → ℝ :=
  fun j => |b j false| - |b j true|

/-- A swap-equivariant choice of coefficient vector gives the required
sign equivariance, including a contrast of exactly zero.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Propositions 2.2–2.3. -/
theorem coefficientStatistic_swap (S : Finset (Fin p)) (b : Fin p → Bool → ℝ) :
    coefficientStatistic (swapCoefficients S b) = flipSigns S (coefficientStatistic b) := by
  funext j
  by_cases hj : j ∈ S
  · simp [coefficientStatistic, swapCoefficients, flipSigns, hj]
  · simp [coefficientStatistic, swapCoefficients, flipSigns, hj]

/-- The paper's reciprocal prior-weight example for a pooled fit, with
`0.05 = 1/20` and the same weight used on each side of the pair.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Section 2.4. -/
noncomputable def reciprocalPrior (b : Fin p → Bool → ℝ) : Fin p → ℝ :=
  fun j => 1 / (1 / 20 + |b j false| + |b j true|)

/-- The pooled reciprocal weights are positive and unchanged by any
simultaneous exchange of the two coefficients of a pair.

Derived here from the positive ridge constant and symmetry of the denominator.

Source: Li et al., <https://doi.org/10.1007/s13571-022-00297-y>, Proposition 2.3. -/
theorem reciprocalPrior_swap (S : Finset (Fin p)) (b : Fin p → Bool → ℝ) :
    reciprocalPrior (swapCoefficients S b) = reciprocalPrior b ∧ ∀ j, 0 < reciprocalPrior b j := by
  constructor
  · funext j
    by_cases hj : j ∈ S
    · simp only [reciprocalPrior, swapCoefficients, ite_eq_left hj, Bool.not_false, Bool.not_true]
      rw [add_right_comm]
    · simp [reciprocalPrior, swapCoefficients, hj]
  · intro j
    unfold reciprocalPrior
    positivity

end Domains.Biology.StatisticalGenetics.KnockoffTransfer
