/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralNetworks.BarronSpace
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! # Discriminatory and sigmoidal activation functions (wanted statement)

Sigmoidal and discriminatory activations on the unit cube `I_n = [0, 1]^n`, and
finite single-hidden-layer superpositions, from G. Cybenko, *Approximation by
superpositions of a sigmoidal function*, Mathematics of Control, Signals, and
Systems 2(4) (1989), 303–314, Section 2.
-/

namespace Cslib.MachineLearning.Cybenko

open MeasureTheory Filter Topology

/-- Ridge function `x ↦ σ (yᵀx + θ)` on the unit cube, where `yᵀx = ∑ i, y i * x i`.

Source: G. Cybenko, *Approximation by superpositions of a sigmoidal function*,
Mathematics of Control, Signals, and Systems 2(4) (1989), Section 2,
`https://doi.org/10.1007/BF02551274`. -/
public def ridgeFunction (σ : ℝ → ℝ) (n : ℕ) (y : Fin n → ℝ) (θ : ℝ) :
    ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ :=
  fun x => σ ((∑ i, y i * (x : Fin n → ℝ) i) + θ)

/-- Bundle of the three Section 2 notions: the sigmoidal predicate, the
discriminatory predicate on `I_n`, and finite single-hidden-layer
superpositions. Specified by `discriminatorySigmoidalDefs`. -/
public structure DiscriminatorySigmoidalData (n : ℕ) where
  IsSigmoidal : (ℝ → ℝ) → Prop
  IsDiscriminatory : (ℝ → ℝ) → Prop
  singleHiddenLayerSuperpositions :
    (ℝ → ℝ) → Set (↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ)

/-- **Sigmoidal, discriminatory, and single-hidden-layer superposition
definitions.** `IsSigmoidal σ` holds iff `σ t → 1` as `t → +∞` and `σ t → 0`
as `t → -∞`. `IsDiscriminatory σ` holds iff every finite signed regular Borel
measure `μ` on `I_n` for which all ridge integrals exist, and which annihilates
every ridge function, is the zero measure. `M(I_n)` is rendered as
`SignedMeasure` on the cube: finiteness is automatic since signed measures are
real-valued, regularity is automatic on the compact cube, and the integrability
hypothesis discharges "for which the integrals exist" (hence almost-everywhere
strong measurability with respect to the total variation of μ).
`singleHiddenLayerSuperpositions σ` is the set of all `G : I_n → ℝ` of the form
`G x = ∑ j, α j * σ (y j ᵀx + θ j)` with `N ≥ 1`. Standing hypothesis `1 ≤ n`
from the page.

Source: G. Cybenko, *Approximation by superpositions of a sigmoidal function*,
Mathematics of Control, Signals, and Systems 2(4) (1989), Section 2,
`https://doi.org/10.1007/BF02551274`. -/
public def_wanted discriminatorySigmoidalDefs (n : ℕ) (hn : 1 ≤ n) :
    { D : DiscriminatorySigmoidalData n //
      (∀ σ : ℝ → ℝ, D.IsSigmoidal σ ↔
        (Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0))) ∧
      (∀ σ : ℝ → ℝ, D.IsDiscriminatory σ ↔
        ∀ μ : SignedMeasure ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n),
          (∀ y : Fin n → ℝ, ∀ θ : ℝ, μ.Integrable (ridgeFunction σ n y θ)) →
          (∀ y : Fin n → ℝ, ∀ θ : ℝ,
            ∫ᵛ x, ridgeFunction σ n y θ x ∂<•μ = 0) →
          μ = 0) ∧
      (∀ (σ : ℝ → ℝ) (G : ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ),
        G ∈ D.singleHiddenLayerSuperpositions σ ↔
          ∃ (N : ℕ) (_ : 1 ≤ N) (α θ : Fin N → ℝ) (y : Fin N → Fin n → ℝ),
            ∀ x, G x = ∑ j, α j * ridgeFunction σ n (y j) (θ j) x) }

end Cslib.MachineLearning.Cybenko
