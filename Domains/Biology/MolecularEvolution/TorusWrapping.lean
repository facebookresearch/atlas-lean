/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith

/-! # Angular coordinates and the torus quotient

The half-open coordinate section is not a topological model for continuous sample
paths at the cut. The torus is the product of additive circles; the wrapping into
the quotient is continuous even though the section is not.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1.
-/

@[expose] public section

open Set MeasureTheory

namespace Domains.Biology.MolecularEvolution.ToroidalDiffusions

/-- The angular period in radians.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
noncomputable def anglePeriod : ℝ := 2 * Real.pi

/-- The angular period is strictly positive.

Derived here from positivity of π.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
theorem anglePeriod_pos : 0 < anglePeriod := by unfold anglePeriod; linarith [Real.pi_pos]

/-- The positive period used by the additive-circle fundamental domain.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Definition 1. -/
instance anglePeriod_fact : Fact (0 < anglePeriod) := ⟨anglePeriod_pos⟩

/-- One real coordinate per angle.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Eq. (3). -/
abbrev Point (ι : Type*) := ι → ℝ

/-- The real torus, with the circle quotient topology on each coordinate.

Derived here by identifying the endpoints of the source's angular coordinates.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
abbrev Torus (ι : Type*) := ι → AddCircle anglePeriod

/-- The displacement associated with an integer winding vector.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
noncomputable def turn {ι : Type*} (k : ι → ℤ) : Point ι := fun i => k i • anglePeriod

/-- Adding two windings adds their displacements.

Derived here componentwise by integer distributivity.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
theorem turn_add {ι : Type*} (k l : ι → ℤ) : turn (k + l) = turn k + turn l := by
  ext i
  exact add_zsmul _ _ _

/-- Reversing an integer winding negates its displacement.

Derived here coordinatewise by integer scalar multiplication.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, Definition 1. -/
theorem turn_neg {ι : Type*} (k : ι → ℤ) : turn (-k) = -turn k := by
  funext i
  simp [turn]

/-- Wrap each Euclidean coordinate into its angular quotient.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
noncomputable def wrap {ι : Type*} (x : Point ι) : Torus ι := fun i => (x i : AddCircle anglePeriod)

/-- Choose the `[-π,π)` representative of each angular coordinate.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
noncomputable def principal {ι : Type*} (θ : Torus ι) : Point ι :=
  fun i => (AddCircle.equivIco anglePeriod (-Real.pi) (θ i) : ℝ)

/-- The Euclidean winding count, obtained by flooring `(x + π)/(2π)`.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
noncomputable def winding {ι : Type*} (x : Point ι) : ι → ℤ :=
  fun i => toIcoDiv anglePeriod_pos (-Real.pi) (x i)

/-- The winding count has the floor formula of Definition 1.

Derived here from the library's half-open reduction.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
theorem winding_apply {ι : Type*} (x : Point ι) (i : ι) :
    winding x i = ⌊(x i + Real.pi) / (2 * Real.pi)⌋ := by
  simp [winding, toIcoDiv_eq_floor, anglePeriod, sub_eq_add_neg]

/-- Angular representatives lie in the source's half-open fundamental interval.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
theorem principal_mem {ι : Type*} (θ : Torus ι) (i : ι) :
    principal θ i ∈ Ico (-Real.pi) Real.pi := by
  have h : -Real.pi + anglePeriod = Real.pi := by unfold anglePeriod; ring
  have hp := (AddCircle.equivIco anglePeriod (-Real.pi) (θ i)).property
  exact ⟨hp.1, hp.2.trans_le h.le⟩

/-- The quotient wrap is invariant under every integer winding displacement.

Derived here because the angular period represents zero in `AddCircle`.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
theorem wrap_add_turn {ι : Type*} (x : Point ι) (k : ι → ℤ) : wrap (x + turn k) = wrap x := by
  ext i
  simp [wrap, turn]

/-- Wrapping a principal representative recovers the given torus point.

Derived here from the half-open equivalence of `AddCircle`.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
theorem wrap_principal {ι : Type*} (θ : Torus ι) : wrap (principal θ) = θ := by
  ext i
  exact AddCircle.coe_equivIco (p := anglePeriod) (a := -Real.pi)

/-- Euclidean position equals its principal representative plus the winding displacement.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
theorem principal_wrap_add_turn {ι : Type*} (x : Point ι) :
    principal (wrap x) + turn (winding x) = x := by
  ext i
  change (AddCircle.equivIco anglePeriod (-Real.pi) (x i : AddCircle anglePeriod) : ℝ) +
    toIcoDiv anglePeriod_pos (-Real.pi) (x i) • anglePeriod = x i
  have he : ((AddCircle.equivIco anglePeriod (-Real.pi) (x i : AddCircle anglePeriod)) : ℝ) =
      toIcoMod anglePeriod_pos (-Real.pi) (x i) := rfl
  rw [he, toIcoMod_add_toIcoDiv_zsmul]

/-- A periodic lift is invariant under every vector of whole angular turns.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
def IsPeriodic {ι B : Type*} (g : Point ι → B) : Prop := ∀ x k, g (x + turn k) = g x

/-- A periodic expression evaluated at the principal representative of the wrapped
position equals the original Euclidean expression.

Derived here by removing the recovered winding from the Euclidean position.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
theorem periodic_principal_wrap {ι B : Type*} {g : Point ι → B} (hg : IsPeriodic g)
    (x : Point ι) : g (principal (wrap x)) = g x := by
  simpa only [principal_wrap_add_turn] using (hg (principal (wrap x)) (winding x)).symm

/-- Wrapping is continuous as a map to the quotient, including the angular cut.

Derived here coordinatewise from the additive-circle quotient map.

Source: García-Portugués et al., <https://arxiv.org/abs/1804.00285v2>, §2, Definition 1. -/
theorem continuous_wrap {ι : Type*} : Continuous (wrap : Point ι → Torus ι) := by
  exact continuous_pi fun i => (AddCircle.continuous_mk' anglePeriod).comp (continuous_apply i)

end Domains.Biology.MolecularEvolution.ToroidalDiffusions
