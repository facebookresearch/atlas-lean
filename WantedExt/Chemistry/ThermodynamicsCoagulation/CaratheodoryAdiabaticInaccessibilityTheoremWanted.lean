/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Connected.Basic

/-! # Carathéodory's adiabatic inaccessibility theorem for the existence of entropy -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open Set Filter Topology
open scoped ContDiff

/-- The value `ω_x(v) = ∑ᵢ aᵢ(x) vⁱ` of the `1`-form `ω = ∑ᵢ aᵢ dxⁱ` on `ℝⁿ` (written with
coordinates `Fin n → ℝ`) whose coefficient functions are `x ↦ a x i`, at the point `x` and on the
tangent vector `v`. -/
def oneFormApply {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (x v : Fin n → ℝ) : ℝ :=
  ∑ i, a x i * v i

/-- The coordinate partial derivative `∂ⱼ f (x)`, i.e. the Fréchet derivative of `f` at `x`
applied to the `j`-th standard basis vector of `ℝⁿ`. -/
noncomputable def coordPartial {n : ℕ} (f : (Fin n → ℝ) → ℝ) (j : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single j 1)

/-- The coefficient `∂ⱼ aₖ - ∂ₖ aⱼ` of `dxʲ ∧ dxᵏ` in the exterior derivative
`dω = ∑_{j<k} (∂ⱼ aₖ - ∂ₖ aⱼ) dxʲ ∧ dxᵏ` of `ω = ∑ᵢ aᵢ dxⁱ`, at the point `x`. -/
noncomputable def exteriorDerivCoeff {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ)
    (j k : Fin n) : ℝ :=
  coordPartial (fun y => a y k) j x - coordPartial (fun y => a y j) k x

/-- The vanishing of the `3`-form `ω ∧ dω` at `x`, written in coordinates: for all indices
`i, j, k`, the cyclic sum `aᵢ (∂ⱼ aₖ - ∂ₖ aⱼ) + aⱼ (∂ₖ aᵢ - ∂ᵢ aₖ) + aₖ (∂ᵢ aⱼ - ∂ⱼ aᵢ)` vanishes
(this cyclic sum is the coefficient of `dxⁱ ∧ dxʲ ∧ dxᵏ` in `ω ∧ dω` for `i < j < k`). -/
def WedgeExteriorDerivVanishes {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∀ i j k : Fin n,
    a x i * exteriorDerivCoeff a x j k + a x j * exteriorDerivCoeff a x k i +
      a x k * exteriorDerivCoeff a x i j = 0

/-- A curve `γ : ℝ → ℝⁿ`, considered on the parameter interval `[0, 1]`, is a piecewise `C¹`
*adiabatic curve* for the `1`-form `ω = ∑ᵢ aᵢ dxⁱ` if:

* it is piecewise `C¹`: there is a partition `0 = t₀ < t₁ < ⋯ < t_k = 1` such that `γ` is `C¹`
  on each closed piece `[t_j, t_{j+1}]` (one-sided derivatives at the break points); and
* `ω_{γ(s)}(γ'(s)) = 0` at every `s ∈ (0, 1)` at which `γ` is differentiable.

Only the values of `γ` on `[0, 1]` matter for the second condition at interior points, and the
pieces cover `[0, 1]`, so `γ` is continuous there. -/
def IsAdiabaticCurve {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  (∃ (k : ℕ) (t : Fin (k + 1) → ℝ), t 0 = 0 ∧ t (Fin.last k) = 1 ∧ StrictMono t ∧
    ∀ j : Fin k, ContDiffOn ℝ 1 γ (Icc (t j.castSucc) (t j.succ))) ∧
  ∀ s ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ s → oneFormApply a (γ s) (deriv γ s) = 0

/-- The set `𝒜_U(x)` of points adiabatically accessible from `x` within `U`: the endpoints
`γ(1)` of piecewise `C¹` adiabatic curves `γ` (for the form with coefficients `a`) with
`γ(0) = x` and `γ([0, 1]) ⊆ U`. -/
def adiabaticallyAccessible {n : ℕ} (a : (Fin n → ℝ) → Fin n → ℝ) (U : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ γ : ℝ → Fin n → ℝ, IsAdiabaticCurve a γ ∧ γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U}

/-- **Carathéodory's adiabatic inaccessibility theorem.** Let `n ≥ 2`, let `D ⊆ ℝⁿ` be open and
connected (the thermodynamic state space in coordinates `x`), and let `ω = ∑ᵢ aᵢ(x) dxⁱ` be a
smooth (`C^∞`) `1`-form on `D` with `ω(x) ≠ 0` for every `x ∈ D` (the heat form). Assume
*Carathéodory's principle*: for every `x ∈ D` and every open neighborhood `U ⊆ D` of `x`, the set
`𝒜_U(x)` of points reachable from `x` by piecewise `C¹` adiabatic curves inside `U` is not a
neighborhood of `x`. Then:

1. `ω ∧ dω = 0` on `D` (in coordinates, `WedgeExteriorDerivVanishes`); and
2. every `x₀ ∈ D` has a connected open neighborhood `V ⊆ D` carrying smooth functions
   `T, S : V → ℝ` with `ω = T dS` on `V` (that is, `aᵢ = T ∂ᵢ S` for every `i`), `T > 0` on `V`
   and `dS ≠ 0` on `V`.

Smoothness of `T` and `S` is `C^∞` (`ContDiffOn ℝ ∞`), not analyticity. The conclusion is local:
no global integrating factor and no identification of `T` with an absolute temperature is
asserted. The converse direction (an integrable form satisfies the principle near `x₀`) and the
triviality of `ω ∧ dω` for `n = 2` are standard remarks and are not part of this statement.

Sources: C. Carathéodory, *Untersuchungen über die Grundlagen der Thermodynamik*, Mathematische
Annalen 67 (1909), no. 3, 355–386, https://doi.org/10.1007/bf01450409; E. H. Lieb and
J. Yngvason, *The physics and mathematics of the second law of thermodynamics*, Physics Reports
310 (1999), no. 1, 1–96, https://doi.org/10.1016/s0370-1573(98)00082-9 (discussion of
Carathéodory's principle). -/
public theorem_wanted caratheodory_adiabatic_inaccessibility {n : ℕ} (hn : 2 ≤ n)
    (D : Set (Fin n → ℝ)) (hDo : IsOpen D) (hDc : IsConnected D)
    (a : (Fin n → ℝ) → Fin n → ℝ) (ha : ContDiffOn ℝ ∞ a D) (ha0 : ∀ x ∈ D, a x ≠ 0)
    (hprinciple : ∀ x ∈ D, ∀ U : Set (Fin n → ℝ), IsOpen U → U ⊆ D → x ∈ U →
      adiabaticallyAccessible a U x ∉ 𝓝 x) :
    (∀ x ∈ D, WedgeExteriorDerivVanishes a x) ∧
    ∀ x₀ ∈ D, ∃ V : Set (Fin n → ℝ), IsOpen V ∧ IsConnected V ∧ x₀ ∈ V ∧ V ⊆ D ∧
      ∃ T S : (Fin n → ℝ) → ℝ, ContDiffOn ℝ ∞ T V ∧ ContDiffOn ℝ ∞ S V ∧
        (∀ x ∈ V, 0 < T x) ∧ (∀ x ∈ V, fderiv ℝ S x ≠ 0) ∧
        ∀ x ∈ V, ∀ i : Fin n, a x i = T x * coordPartial S i x

end WantedExt.Chemistry.ThermodynamicsCoagulation
