/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

namespace WantedExt.Biology.MultivariableMendelianRandomizationWanted

open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

/-- A pair `(θ, r)` fits the multivariable summary-data equations when, for every instrument `i`,
the outcome association equals the pleiotropic effect plus the exposure-association vector dotted
with the direct effects: `bY i = r i + dotProduct (bX i) θ`. -/
def Fits {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ) : Prop :=
  ∀ i, bY i = r i + dotProduct (bX i) θ

/-- Instruments with zero pleiotropic effect. -/
noncomputable def validInstruments {m : ℕ} (r : Fin m → ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => r i = 0

/-- A fitting pair has as many valid instruments as any other fitting pair. -/
def Admissible {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ) : Prop :=
  Fits bX bY θ r ∧ ∀ (θ' : Fin L → ℝ) (r' : Fin m → ℝ),
    Fits bX bY θ' r' → (validInstruments r').card ≤ (validInstruments r).card

/-- The ground truth is admissible and every admissible pair equals it. -/
def Identifiable {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ) : Prop :=
  Admissible bX bY θ r ∧ ∀ (θ' : Fin L → ℝ) (r' : Fin m → ℝ),
    Admissible bX bY θ' r' → θ' = θ ∧ r' = r

/-- The multivariable plurality condition: the rows of `bX` at the valid instruments (those with
`r i = 0`) have full column rank `L`, and for every nonzero `c : Fin L → ℝ` strictly fewer
instruments satisfy `r i = dotProduct (bX i) c` than there are valid instruments. -/
noncomputable def Plurality {m L : ℕ} (bX : Matrix (Fin m) (Fin L) ℝ)
    (r : Fin m → ℝ) : Prop := by
  classical
  exact (bX.submatrix (fun i : {i : Fin m // r i = 0} => i.val) id).rank = L ∧
    ∀ c : Fin L → ℝ, c ≠ 0 →
      (Finset.univ.filter fun i => r i = dotProduct (bX i) c).card <
        (validInstruments r).card

/-- For true marginal associations of finitely many independent genetic instruments with
nonzero exposure-association vectors, the direct effects and pleiotropic effects in the
multivariable summary-data model are identifiable exactly when the valid association matrix
has full column rank and the multivariable plurality rule holds. The strict comparison is
written for every nonzero displacement, equivalently exceeding the maximum competing count.
Full column rank entails that the number of valid instruments is at least the number of
exposures.

With one exposure, this is the univariable plurality rule for pleiotropic-effect ratios;
equivalently, every group of invalid instruments sharing an outcome-association ratio is
smaller than the valid group. The scalar ratios reuse `ratioEstimate`. The summary-data
model is the multivariable analogue of the decomposition in `LinearMomentModel`.

Source: Zhaotong Lin, Haoran Xue, Wei Pan, "Robust multivariable Mendelian randomization
based on constrained maximum likelihood", The American Journal of Human Genetics (2023),
https://doi.org/10.1016/j.ajhg.2023.02.014. -/
public theorem_wanted identifiable_iff_plurality (m L : ℕ)
    (bX : Matrix (Fin m) (Fin L) ℝ) (bY : Fin m → ℝ)
    (θ : Fin L → ℝ) (r : Fin m → ℝ)
    (hX : ∀ i, bX i ≠ 0) (hmodel : Fits bX bY θ r) :
    (Identifiable bX bY θ r ↔ Plurality bX r) ∧
      (Plurality bX r → L ≤ (validInstruments r).card) ∧
      (∀ (_hL : L = 1) (l : Fin L),
        (Plurality bX r ↔ ∀ c : ℝ, c ≠ 0 →
          (Finset.univ.filter fun i => ratioEstimate (fun j => bX j l) r i = c).card <
            (validInstruments r).card) ∧
        (Plurality bX r ↔ ∀ a : ℝ, a ≠ θ l →
          (Finset.univ.filter fun i => r i ≠ 0 ∧
            ratioEstimate (fun j => bX j l) bY i = a).card <
              (validInstruments r).card))

end WantedExt.Biology.MultivariableMendelianRandomizationWanted
