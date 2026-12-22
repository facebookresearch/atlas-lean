/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Norms for weak forward stability of the early tumour state model

Agosti, Beretta, Cavaterra, Fornoni and Rocca, [arXiv:2409.15925v1](https://arxiv.org/abs/2409.15925v1),
§3, use `H = L²(Ω)`, `V = H¹(Ω)` and `W = {w ∈ H²(Ω) | ∂ν w = 0}`. The `W` norm is
`(‖w‖_H² + ‖Δw‖_H²)^(1/2)`. Membership uses the existing weak Green identity
`MemNeumannH2`, not zero boundary values. Weak spatial derivative witnesses in the trajectory
norms are the actual weak derivatives, unique almost everywhere on an open domain.

For the dual part, use the distribution on finite sums of tensors `θ(t) ζ(x)`, with
`θ ∈ C_c^∞(0,T)` and `ζ` in `V` or `W`. These tensors span a dense subspace of `L²(0,T;V)`
or `L²(0,T;W)`: finite-valued simple functions are dense in the Bochner space and their scalar
time factors can be approximated by compactly supported smooth functions in `L²(0,T)`.
Taking the supremum over the unit ball of the entire tensor span, not each rank-one tensor
separately, gives the norm of the bounded extension when one exists. With the domain hypotheses
of the source, `V` and `W` are Hilbert spaces (the Neumann subspace is closed and the graph norm
is equivalent to its `H²` norm). The Hilbert-space Riesz identification in time gives the
`L²(0,T;V*)` or `L²(0,T;W*)` norm. The time derivative acts by
`-∫ u ∂ₜψ`; no `L²(0,T;H)` time derivative of `u` is required. We use the ordinary Hilbert
sum of squares for the two time components of `H¹` and the sum norm on intersections.

The norms below take values in `ℝ≥0∞`; an absent spatial derivative witness or an unbounded
distribution does not acquire a spurious finite value through a conversion to `ℝ`.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CahnHilliardEarlyStates

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open scoped ENNReal NNReal BigOperators

set_option autoImplicit false

variable {n : ℕ}

/-- Spatial test spaces in the stability estimate: `V = H¹(Ω)` and the homogeneous Neumann
space `W` with the Laplacian graph norm. -/
inductive StabilitySpace
  /-- The full `H¹` space, with no zero-boundary condition. -/
  | h1
  /-- The `H²` space with zero normal derivative, not zero trace. -/
  | neumannH2

/-- The spatial `L²` norm on `Ω`, extended-valued. -/
noncomputable def spatialL2Norm (Ω : Set (E n)) (v : E n → ℝ) : ℝ≥0∞ :=
  eLpNorm v 2 (volume.restrict Ω)

/-- The spatial `H¹` norm computed with a supplied weak gradient `Dv`. -/
noncomputable def spatialH1Norm (Ω : Set (E n)) (v : E n → ℝ)
    (Dv : Fin n → E n → ℝ) : ℝ≥0∞ :=
  (spatialL2Norm Ω v ^ 2 + ∑ i, spatialL2Norm Ω (Dv i) ^ 2) ^ (1 / 2 : ℝ)

/-- The `L²` norm on `(0,T) × Ω`, with curried time-first arguments. -/
noncomputable def cylinderL2Norm (Ω : Set (E n)) (T : ℝ) (u : ℝ → E n → ℝ) : ℝ≥0∞ :=
  eLpNorm (Function.uncurry u) 2 (volume.restrict (Ioo 0 T ×ˢ Ω))

/-- The essential supremum in time of the spatial `L²` norm. -/
noncomputable def timeEssSupL2Norm (Ω : Set (E n)) (T : ℝ) (u : ℝ → E n → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => spatialL2Norm Ω (u t)) ∞ (volume.restrict (Ioo 0 T))

/-- The `L²`-in-time spatial norm for the supplied derivatives: use the gradient in `V`, and
use just the Laplacian in the Neumann graph norm of `W`. -/
noncomputable def spatialEnergyNorm (Ω : Set (E n)) (T : ℝ) (X : StabilitySpace)
    (u : ℝ → E n → ℝ) (Du : Fin n → ℝ → E n → ℝ) (Lu : ℝ → E n → ℝ) : ℝ≥0∞ :=
  let spatial := match X with
    | .h1 => ∑ i, cylinderL2Norm Ω T (Du i) ^ 2
    | .neumannH2 => cylinderL2Norm Ω T Lu ^ 2
  (cylinderL2Norm Ω T u ^ 2 + spatial) ^ (1 / 2 : ℝ)

/-- The `L²(0,T;V)` norm or `L²(0,T;W)` graph norm using the corresponding canonical weak
spatial derivative witnesses. It is `⊤` when there is no such witness. -/
noncomputable def spatialTrajectoryNorm (Ω : Set (E n)) (T : ℝ) (X : StabilitySpace)
    (u : ℝ → E n → ℝ) : ℝ≥0∞ :=
  ⨅ (Du : Fin n → ℝ → E n → ℝ) (Lu : ℝ → E n → ℝ)
    (_ : match X with
      | .h1 => IsL2H1 Ω T u Du
      | .neumannH2 => IsL2W Ω T u Du Lu), spatialEnergyNorm Ω T X u Du Lu

/-- Without an `L²(0,T;W)` witness the Neumann graph norm is infinite. -/
theorem spatialTrajectoryNorm_neumannH2_eq_top {Ω : Set (E n)} {T : ℝ}
    {u : ℝ → E n → ℝ} (h : ¬ ∃ Du Lu, IsL2W Ω T u Du Lu) :
    spatialTrajectoryNorm Ω T .neumannH2 u = ⊤ := by
  apply top_unique
  refine le_iInf fun Du => le_iInf fun Lu => le_iInf fun hw => ?_
  exact (h ⟨Du, Lu, hw⟩).elim

private theorem sqrt_sq (a : ℝ≥0∞) : (a ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = a := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- A constant on a finite-volume spatial set has zero Laplacian and satisfies the
homogeneous Neumann condition; its `L²(0,T;W)` graph norm is its cylinder `L²` norm. -/
theorem spatialTrajectoryNorm_neumannH2_const {Ω : Set (E n)} (hΩ : volume Ω < ⊤)
    (T a : ℝ) :
    spatialTrajectoryNorm Ω T .neumannH2 (fun _ _ => a) = cylinderL2Norm Ω T (fun _ _ => a) := by
  have hw := isL2W_const hΩ T a
  apply le_antisymm
  · refine iInf_le_of_le (fun _ _ _ => 0) (iInf_le_of_le (fun _ _ => 0) (iInf_le_of_le hw ?_))
    have hz : cylinderL2Norm Ω T (fun _ _ => 0) = 0 := eLpNorm_fun_zero
    change (cylinderL2Norm Ω T (fun _ _ => a) ^ 2 +
      cylinderL2Norm Ω T (fun _ _ => 0) ^ 2) ^ (1 / 2 : ℝ) ≤ _
    rw [hz, zero_pow (by decide : 2 ≠ 0), add_zero, sqrt_sq]
  · refine le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => ?_
    rw [← sqrt_sq (cylinderL2Norm Ω T (fun _ _ => a))]
    apply ENNReal.rpow_le_rpow (le_self_add) (by norm_num)

/-- A finite sum of time-space tensors. Its time factors have compact support inside `(0,T)`.
Each spatial factor comes with the weak derivatives certifying membership in `V` or `W`.
In the `V` case the unused Laplacian data can be set to zero. -/
structure SobolevTensorTest (Ω : Set (E n)) (T : ℝ) (X : StabilitySpace) where
  /-- Number of summands. -/
  size : ℕ
  /-- Compactly supported smooth time factors. -/
  time : Fin size → ℝ → ℝ
  /-- Spatial factors. -/
  space : Fin size → E n → ℝ
  /-- Weak gradients of the spatial factors. -/
  grad : Fin size → Fin n → E n → ℝ
  /-- Weak Laplacians of the spatial factors for `W`. -/
  lap : Fin size → E n → ℝ
  /-- The time factors are actual time test functions. -/
  time_test : ∀ j, IsTimeTest T (time j)
  /-- The space factors belong to the selected Sobolev space. -/
  space_test : ∀ j, match X with
    | .h1 => IsWeakGradient Ω (space j) (grad j)
    | .neumannH2 => MemNeumannH2 Ω (space j) (grad j) (lap j)

/-- The test function or its time derivative (when `differentiate` is true), computed by
differentiating the scalar time factors. -/
noncomputable def SobolevTensorTest.eval {Ω : Set (E n)} {T : ℝ} {X : StabilitySpace}
    (ψ : SobolevTensorTest Ω T X) (differentiate : Bool) (t : ℝ) (x : E n) : ℝ :=
  ∑ j, (if differentiate then deriv (ψ.time j) t else ψ.time j t) * ψ.space j x

/-- The `L²(0,T;V)` or `L²(0,T;W)` norm of the whole test function, including cross terms
between the tensor summands. -/
noncomputable def SobolevTensorTest.norm {Ω : Set (E n)} {T : ℝ} {X : StabilitySpace}
    (ψ : SobolevTensorTest Ω T X) : ℝ≥0∞ :=
  spatialEnergyNorm Ω T X (ψ.eval false)
    (fun i t x => ∑ j, ψ.time j t * ψ.grad j i x)
    (fun t x => ∑ j, ψ.time j t * ψ.lap j x)

/-- The absolute value of the distributional test pairing. In the derivative case this is the
absolute value of `-∫ u ∂ₜψ`, so the minus sign can be omitted inside the absolute value. -/
noncomputable def SobolevTensorTest.pairing {Ω : Set (E n)} {T : ℝ} {X : StabilitySpace}
    (ψ : SobolevTensorTest Ω T X) (differentiate : Bool) (u : ℝ → E n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |∫ p in Ioo 0 T ×ˢ Ω, u p.1 p.2 * ψ.eval differentiate p.1 p.2|

/-- The dual `L²` norm of either `u` or its distributional time derivative. The supremum is
over all tests of norm at most one. Return `⊤` outside the ambient `L²(Q_T)` class so that a
nonintegrable input cannot appear to have zero dual norm through the Bochner convention.
The trajectories in `IsWeakSolution` lie in this ambient class. -/
noncomputable def timeDualComponent (Ω : Set (E n)) (T : ℝ) (X : StabilitySpace)
    (differentiate : Bool) (u : ℝ → E n → ℝ) : ℝ≥0∞ := by
  classical
  exact if MemL2Q Ω T u then
    ⨆ (ψ : SobolevTensorTest Ω T X) (_ : ψ.norm ≤ 1), ψ.pairing differentiate u
  else ⊤

/-- Every unit tensor test is bounded by the dual component, including when that component
is infinite. -/
theorem SobolevTensorTest.pairing_le_timeDualComponent {Ω : Set (E n)} {T : ℝ} {X : StabilitySpace}
    (ψ : SobolevTensorTest Ω T X) (hψ : ψ.norm ≤ 1) (differentiate : Bool) (u : ℝ → E n → ℝ) :
    ψ.pairing differentiate u ≤ timeDualComponent Ω T X differentiate u := by
  classical
  unfold timeDualComponent
  split_ifs
  · exact le_iSup_of_le ψ (le_iSup_of_le hψ le_rfl)
  · exact le_top

/-- For an ambient `L²` trajectory, a bound on the dual component is equivalent to the same
bound on every test in the unit ball of the tensor span. -/
theorem timeDualComponent_le_iff {Ω : Set (E n)} {T : ℝ} {X : StabilitySpace}
    {u : ℝ → E n → ℝ} (hu : MemL2Q Ω T u) (differentiate : Bool) (C : ℝ≥0∞) :
    timeDualComponent Ω T X differentiate u ≤ C ↔
      ∀ ψ : SobolevTensorTest Ω T X, ψ.norm ≤ 1 → ψ.pairing differentiate u ≤ C := by
  classical
  simp only [timeDualComponent, ite_eq_left hu, iSup_le_iff]

/-- The distributional norm is independent of the almost-everywhere representative on the
cylinder. -/
theorem timeDualComponent_congr_ae {Ω : Set (E n)} {T : ℝ} {X : StabilitySpace}
    {u v : ℝ → E n → ℝ} (differentiate : Bool)
    (h : Function.uncurry u =ᵐ[volume.restrict (Ioo 0 T ×ˢ Ω)] Function.uncurry v) :
    timeDualComponent Ω T X differentiate u = timeDualComponent Ω T X differentiate v := by
  classical
  have hm : MemL2Q Ω T u ↔ MemL2Q Ω T v := memLp_congr_ae h
  have hp (ψ : SobolevTensorTest Ω T X) :
      ψ.pairing differentiate u = ψ.pairing differentiate v := by
    unfold SobolevTensorTest.pairing
    apply congrArg (fun r : ℝ => ENNReal.ofReal |r|)
    apply integral_congr_ae
    filter_upwards [h] with p hp
    change u p.1 p.2 = v p.1 p.2 at hp
    rw [hp]
  simp only [timeDualComponent, hm, hp]

/-- Inputs outside the ambient `L²` class give an infinite component, not zero. -/
theorem timeDualComponent_eq_top {Ω : Set (E n)} {T : ℝ} {X : StabilitySpace}
    {u : ℝ → E n → ℝ} (differentiate : Bool) (h : ¬ MemL2Q Ω T u) :
    timeDualComponent Ω T X differentiate u = ⊤ := by
  classical
  simp [timeDualComponent, h]

/-- Both dual components vanish on the zero trajectory. -/
@[simp] theorem timeDualComponent_zero (Ω : Set (E n)) (T : ℝ) (X : StabilitySpace)
    (differentiate : Bool) : timeDualComponent Ω T X differentiate 0 = 0 := by
  classical
  have hz : MemL2Q Ω T (0 : ℝ → E n → ℝ) := MemLp.zero
  simp [timeDualComponent, hz, SobolevTensorTest.pairing]

/-- The `H¹(0,T;V*)` or `H¹(0,T;W*)` norm in the dual test formulation, retaining both the
zeroth-order and derivative components. -/
noncomputable def dualTimeH1Norm (Ω : Set (E n)) (T : ℝ) (X : StabilitySpace)
    (u : ℝ → E n → ℝ) : ℝ≥0∞ :=
  (timeDualComponent Ω T X false u ^ 2 + timeDualComponent Ω T X true u ^ 2) ^
    (1 / 2 : ℝ)

/-- The sum of the three trajectory norms on the left side of the weak stability estimate
(3.6): `H¹_t W* ∩ L∞_t H ∩ L²_t W` for phase, `L²_t H` for chemical potential, and
`H¹_t V* ∩ L∞_t H ∩ L²_t V` for nutrient. Arguments are actual differences of trajectories. -/
noncomputable def weakStabilityNorm (Ω : Set (E n)) (T : ℝ)
    (φ μ σ : ℝ → E n → ℝ) : ℝ≥0∞ :=
  dualTimeH1Norm Ω T .neumannH2 φ + timeEssSupL2Norm Ω T φ +
    spatialTrajectoryNorm Ω T .neumannH2 φ + cylinderL2Norm Ω T μ +
    dualTimeH1Norm Ω T .h1 σ + timeEssSupL2Norm Ω T σ + spatialTrajectoryNorm Ω T .h1 σ

end Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
