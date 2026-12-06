/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.ProjectedElementaryModesWanted

/-!
# Elementary flux patterns

Elementary flux patterns are recovered by filtering the supports of projected cone elementary modes.
-/

@[expose] public section

namespace WantedExt.Biology.ElementaryFluxPatternsWanted

open WantedExt.Biology.ProjectedElementaryModesWanted

/-- A flux pattern is a nonempty support of a feasible projected flux. -/
def IsFluxPattern {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (F : Set (Fin p)) : Prop :=
  F.Nonempty ∧ ∃ x ∈ projectedFluxCone S, Function.support x = F

/-- An elementary flux pattern cannot be a union of flux patterns each different from itself. -/
def IsElementaryFluxPattern {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (F : Set (Fin p)) : Prop :=
  IsFluxPattern S F ∧
    ¬ ∃ A : Set (Set (Fin p)),
      (∀ G ∈ A, IsFluxPattern S G ∧ G ≠ F) ∧ ⋃₀ A = F

/-- A projected cone elementary mode is a nonzero representative of an extreme ray of the
projected flux cone. -/
def IsProjectedConeElementaryMode {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (x : Fin p → ℝ) : Prop :=
  x ≠ 0 ∧ IsExtreme ℝ (projectedFluxCone S)
    ((fun a : ℝ => a • x) '' Set.Ici 0)

/-- For a finite metabolic network with all reactions irreversible, every elementary flux
pattern is the support of a projected cone elementary mode (ProCEM). More precisely, the
elementary flux patterns are obtained from the set of ProCEM supports by discarding supports
that are unions of other ProCEM supports. Taking the image of `Function.support` identifies
equal supports, even when their extreme rays differ. ProCEMs retain the flux ratios, and their
supports need not all be elementary flux patterns. The projected cone is pointed because its
coordinates are nonnegative.

Source: S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone
projection", Algorithms for Molecular Biology 7 (2012), 17, Theorem 2 and Algorithm 1 (Table 2),
doi:10.1186/1748-7188-7-17. -/
theorem_wanted isElementaryFluxPattern_iff_extremeRay_support {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (F : Set (Fin p)) :
    IsElementaryFluxPattern S F ↔
      F ∈ Function.support '' {x | IsProjectedConeElementaryMode S x} ∧
      ¬ ∃ A : Set (Set (Fin p)),
        (∀ G ∈ A,
          G ∈ Function.support '' {x | IsProjectedConeElementaryMode S x} ∧ G ≠ F) ∧
        ⋃₀ A = F

end WantedExt.Biology.ElementaryFluxPatternsWanted
