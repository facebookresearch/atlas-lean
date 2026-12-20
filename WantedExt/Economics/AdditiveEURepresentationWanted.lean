/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Preference.Basic
public import WantedExt.Economics.MenuSupportFunctionsWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace MathlibExt.Economics.AdditiveEURepresentationWanted

open MeasureTheory PreferenceRelation MenuSupportFunctionsWanted

def IsMenu (Z : Type*) [Fintype Z] (A : Set (Z → ℝ)) : Prop :=
  A.Nonempty ∧ IsClosed A ∧ A ⊆ lotterySimplex Z

noncomputable def menuHausdorffDist (Z : Type*) [Fintype Z]
    (A B : Set (Z → ℝ)) : ℝ :=
  Metric.hausdorffDist (WithLp.toLp 2 '' A) (WithLp.toLp 2 '' B)

def IsWeakOrder (Z : Type*) [Fintype Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  (∀ A, IsMenu Z A → ∀ B, IsMenu Z B → R A B ∨ R B A) ∧
  (∀ A, IsMenu Z A → ∀ B, IsMenu Z B → ∀ C, IsMenu Z C →
    R A B → R B C → R A C)

def VNMContinuous (Z : Type*) [Fintype Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  ∀ A, IsMenu Z A → ∀ B, IsMenu Z B → ∀ C, IsMenu Z C →
    StrictPref R A B → StrictPref R B C →
    ∃ α αbar : ℝ, α ∈ Set.Ioo 0 1 ∧ αbar ∈ Set.Ioo 0 1 ∧
      StrictPref R (menuMixture Z A C α) B ∧
      StrictPref R B (menuMixture Z A C αbar)

def LipschitzContinuous (Z : Type*) [Fintype Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  ∃ Astar Aunder : Set (Z → ℝ), IsMenu Z Astar ∧ IsMenu Z Aunder ∧
    ∃ M : ℝ, 0 < M ∧
      ∀ A, IsMenu Z A → ∀ B, IsMenu Z B → ∀ α : ℝ, α ∈ Set.Ioo 0 1 →
        menuHausdorffDist Z A B ≤ α / M →
        R (menuMixture Z A Astar (1 - α)) (menuMixture Z B Aunder (1 - α))

def StronglyContinuous (Z : Type*) [Fintype Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  VNMContinuous Z R ∧ LipschitzContinuous Z R

def Independent (Z : Type*) [Fintype Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  ∀ A, IsMenu Z A → ∀ B, IsMenu Z B → StrictPref R A B →
    ∀ C, IsMenu Z C → ∀ α : ℝ, α ∈ Set.Ioc 0 1 →
      StrictPref R (menuMixture Z A C α) (menuMixture Z B C α)

noncomputable def HasAdditiveEURepresentation (Z : Type*) [Fintype Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) : Prop :=
  letI : MeasurableSpace (tangentSphere Z) := borel (tangentSphere Z)
  ∃ ν : SignedMeasure (tangentSphere Z),
    IsFiniteMeasure ν.totalVariation ∧
    (∀ A, IsMenu Z A → Integrable (fun u : tangentSphere Z =>
      supportFunction Z A u.val) ν.totalVariation) ∧
    (let V : Set (Z → ℝ) → ℝ := fun A =>
      ∫ᵛ u : tangentSphere Z, supportFunction Z A u.val ∂•ν
    ∀ A, IsMenu Z A → ∀ B, IsMenu Z B → (R A B ↔ V B ≤ V A))

/-- **Additive expected-utility representation of menu preferences.** Let `Z` be
a nonempty finite prize type, `Δ(Z) = {p : Z → ℝ | p ≥ 0, ∑ z, p z = 1}`,
and menus be its nonempty closed subsets, without a convexity requirement.
The Hausdorff distance uses the Euclidean metric, through `WithLp.toLp 2`.
Mixtures are `αA + (1 - α)B`, and
`U = {u : Z → ℝ | ∑ z, u z = 0, ∑ z, u z ^ 2 = 1}` has its Borel σ-algebra.

An arbitrary relation `R`, restricted to menus, has an additive EU
representation if and only if it is complete and transitive, strongly
continuous, and independent. Strong continuity consists of: for
`A ≻ B ≻ C`, some `α, αbar ∈ (0, 1)` satisfy
`αA + (1 - α)C ≻ B ≻ αbar A + (1 - αbar)C`; and there are fixed menus
`Astar, Aunder` and `M > 0` such that, for all menus `A, B` and `α ∈ (0, 1)`,
`d_h(A, B) ≤ α / M` implies
`(1 - α)A + α Astar ≿ (1 - α)B + α Aunder`.
Independence requires `A ≻ B` to imply
`αA + (1 - α)C ≻ αB + (1 - α)C` for every menu `C` and `α ∈ (0, 1]`.
Here strict preference is `R A B ∧ ¬ R B A`.

The representation is a countably additive signed Borel measure `ν` on `U`
with finite total variation, each menu's support function integrable against
that total variation, and
`V(A) = ∫_U max_{p ∈ A} ∑ z, u z * p z ν(du)` satisfying
`R A B ↔ V(B) ≤ V(A)` on menus. The maximum is encoded by the existing
`supportFunction` as a supremum. Nonemptiness of the prize type and the
integrability condition are explicit domain and integral conventions.

Source: T. Sarver, "Anticipating regret: why fewer options may be better",
_Econometrica_ 76(2) (2008), 263–305,
https://doi.org/10.1111/j.1468-0262.2008.00834.x,
Section 3.1, Definition 2, Theorem 2, and footnote 7. -/
theorem_wanted additiveEURepresentation_iff_axioms
    (Z : Type*) [Fintype Z] [Nonempty Z]
    (R : Set (Z → ℝ) → Set (Z → ℝ) → Prop) :
    HasAdditiveEURepresentation Z R ↔
      IsWeakOrder Z R ∧ StronglyContinuous Z R ∧ Independent Z R

end MathlibExt.Economics.AdditiveEURepresentationWanted
