/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Coresets for directional width

D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 25, “Directional Width and Coresets”.
-/

@[expose] public section

namespace DirectionalWidthCoreset

/-- The maximum projection minus the minimum projection of a finite nonempty point set.
For a unit direction, this is the distance between the two supporting hyperplanes orthogonal
to that direction that sandwich the point set. -/
noncomputable def directionalWidth {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  P.sup' hP (fun p => inner ℝ p u) - P.inf' hP (fun p => inner ℝ p u)

/-- The predicate for an `ε`-coreset for directional width of a finite nonempty point set `P`
in `ℝ^d`, where `0 < ε < 1`: a point set `C` is a coreset exactly when it is a nonempty subset
of `P` and its width in every unit direction is at least `(1 - ε)` times the width of `P`.

Source: D. M. Mount, *CMSC 754: Computational Geometry*, University of Maryland,
Spring 2020, Lecture 25, “Directional Width and Coresets”. -/
def_wanted coresetPredicate (d : ℕ) (P : Finset (EuclideanSpace ℝ (Fin d)))
    (hP : P.Nonempty) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    {isCoreset : Finset (EuclideanSpace ℝ (Fin d)) → Prop //
      ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
        isCoreset C ↔ ∃ hC : C.Nonempty, C ⊆ P ∧
          ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 →
            (1 - ε) * directionalWidth P hP u ≤ directionalWidth C hC u}

end DirectionalWidthCoreset
