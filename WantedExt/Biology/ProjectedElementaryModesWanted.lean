/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Notation.Support
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Projected cone elementary modes

Extreme rays of a projected irreversible flux cone come from original elementary modes.
-/

@[expose] public section

namespace WantedExt.Biology.ProjectedElementaryModesWanted

open Matrix

/-- The steady-state flux cone with all reactions irreversible. The left summand indexes
the kept reactions and the right summand indexes the discarded reactions. -/
def fluxCone {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    Set ((Fin p ⊕ Fin q) → ℝ) :=
  {v | S *ᵥ v = 0 ∧ ∀ i, 0 ≤ v i}

/-- The projection of the flux cone onto the kept reaction coordinates. -/
def projectedFluxCone {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) :
    Set (Fin p → ℝ) :=
  {x | ∃ y : Fin q → ℝ, Sum.elim x y ∈ fluxCone S}

/-- An elementary mode is a nonzero feasible flux whose support is minimal among
nonzero feasible fluxes, using all original reaction coordinates. -/
def IsElementaryMode {m p q : ℕ} (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ)
    (e : (Fin p ⊕ Fin q) → ℝ) : Prop :=
  e ∈ fluxCone S ∧ e ≠ 0 ∧
    ∀ v ∈ fluxCone S, v ≠ 0 → ¬ Function.support v ⊂ Function.support e

/-- For a finite metabolic network with all reactions irreversible, every projected cone
elementary mode is a projected elementary mode up to strictly positive scaling: if `x ≠ 0`
generates an extreme ray of the projected flux cone, there are an original elementary mode `e`
and a scalar `a > 0` with `x = a • (fun i => e (Sum.inl i))`. The extreme-ray condition says
that the closed ray `{a • x | a ≥ 0}` is an extreme subset of the projected cone.

Source: S.-A. Marashi, L. David, A. Bockmayr, "Analysis of metabolic subnetworks by flux cone
projection", Algorithms for Molecular Biology 7 (2012), 17, Theorem 1,
doi:10.1186/1748-7188-7-17. -/
theorem_wanted exists_elementaryMode_of_projected_extremeRay {m p q : ℕ}
    (S : Matrix (Fin m) (Fin p ⊕ Fin q) ℝ) (x : Fin p → ℝ) (hx : x ≠ 0)
    (hRay : IsExtreme ℝ (projectedFluxCone S)
      ((fun a : ℝ => a • x) '' Set.Ici 0)) :
    ∃ (e : (Fin p ⊕ Fin q) → ℝ) (a : ℝ),
      IsElementaryMode S e ∧ 0 < a ∧ x = a • (fun i => e (Sum.inl i))

end WantedExt.Biology.ProjectedElementaryModesWanted
