/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.WindingNumber
public import MathlibExt.Physics.ProbabilityCurrentContinuity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import Mathlib.Topology.Covering.FundamentalGroupCircle

open Set Matrix MeasureTheory
open scoped BigOperators

namespace WantedExt.Physics

namespace FluxoidQuantization

@[expose] public def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

@[expose] public def edge (j : Fin 4) (s : ℝ) : ℝ × ℝ :=
  ![(s, 0), (1, s), (1 - s, 1), (0, 1 - s)] j

@[expose] public noncomputable def curl (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(fderiv ℝ A x (Pi.single 1 1)) 2 - (fderiv ℝ A x (Pi.single 2 1)) 1,
    (fderiv ℝ A x (Pi.single 2 1)) 0 - (fderiv ℝ A x (Pi.single 0 1)) 2,
    (fderiv ℝ A x (Pi.single 0 1)) 1 - (fderiv ℝ A x (Pi.single 1 1)) 0]

@[expose] public noncomputable def surfaceFlux (A : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (N : ℕ) (r : Fin N → ℝ × ℝ → Fin 3 → ℝ) : ℝ :=
  ∑ i, ∫ p in square,
    curl A (r i p) ⬝ᵥ
      (fderivWithin ℝ (r i) square p (1, 0) ⨯₃
        fderivWithin ℝ (r i) square p (0, 1))

@[expose] public def Spans (γ : ℝ → Fin 3 → ℝ) (V : Set (Fin 3 → ℝ))
    (N : ℕ) (r : Fin N → ℝ × ℝ → Fin 3 → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ 2 (r i) square ∧ MapsTo (r i) square V) ∧
  InjOn γ (Ico 0 1) ∧
  ∃ σ : (Fin N × Fin 4) → Fin N × Fin 4,
    (∀ e, σ (σ e) = e) ∧
    (∀ e, σ e ≠ e → ∀ s ∈ Icc (0 : ℝ) 1,
      r e.1 (edge e.2 s) = r (σ e).1 (edge (σ e).2 (1 - s))) ∧
    ∃ n : ℕ, 0 < n ∧ ∃ t : Fin (n + 1) → ℝ,
      StrictMono t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 ∧
      ∃ b : Fin n → Fin N × Fin 4, Function.Injective b ∧
        (∀ e, σ e = e ↔ e ∈ range b) ∧
        ∃ u : Fin n → ℝ → ℝ,
          (∀ i, ContDiffOn ℝ 1 (u i) (Icc 0 1) ∧
            StrictMonoOn (u i) (Icc 0 1) ∧ u i 0 = 0 ∧ u i 1 = 1) ∧
        ∀ i : Fin n, ∀ s ∈ Icc (0 : ℝ) 1,
          r (b i).1 (edge (b i).2 (u i s)) =
            γ (t i.castSucc + (t i.succ - t i.castSucc) * s)

end FluxoidQuantization

/-- **Fluxoid quantization along a current-free loop.**
Let `d ≥ 2`, let `U ⊆ ℝᵈ` be open, and let `m, ℏ > 0` and `q ≠ 0`.
Let `ψ` be continuously differentiable and nowhere zero on `U`, let `A` be continuous on `U`,
and let `γ : [0,1] → U` be a closed piecewise continuously differentiable curve.
Use the prerequisite's probability current with time-independent fields. If this current
vanishes everywhere on `γ`, then `∮γ A · dℓ = (2πℏ/q) w`, where `w : ℤ` is Mathlib's winding
number of the phase loop `s ↦ arg (ψ (γ s))` in `ℝ/(2πℤ)`.

In dimension three, suppose `A` extends to a continuously differentiable field `A'` on an
open set `V` containing `U` and a compact oriented surface. Then its magnetic flux is also
`(2πℏ/q) w`. Here a piecewise smooth surface is represented by finitely many `C²` patches
`rᵢ : [0,1]² → ℝ³`, with orientation `∂₁rᵢ × ∂₂rᵢ`. Interior edges are paired with reversed
parametrizations; the remaining edges, in order, are exactly one traversal of the simple
boundary `γ`, using increasing `C¹` reparametrizations fixing `0` and `1` on each interval
of a finite partition of `[0,1]`. Flux is the sum of the Lebesgue integrals of
`curl A' (rᵢ) · (∂₁rᵢ × ∂₂rᵢ)` over the squares. The surface need not lie in `U`.
Feynman, Leighton and Sands derive flux quantization for a current-free path inside a
superconducting ring. The source does not state the arbitrary-dimensional circulation result
or the finite-patch surface formulation in this generality.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Vol. III, New Millennium Edition, §§21-5 and 21-7,
https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S7. -/
public theorem_wanted fluxoid_quantization
    (d : ℕ) (hd : 2 ≤ d) (U : Set (Fin d → ℝ)) (hU : IsOpen U)
    (m ℏ q : ℝ) (hm : 0 < m) (hℏ : 0 < ℏ) (hq : q ≠ 0)
    (ψ : (Fin d → ℝ) → ℂ) (hψ : ContDiffOn ℝ 1 ψ U)
    (hψne : ∀ x ∈ U, ψ x ≠ 0)
    (A : (Fin d → ℝ) → Fin d → ℝ) (hA : ContinuousOn A U)
    (x₀ : Fin d → ℝ) (γ : Path x₀ x₀)
    (hγU : ∀ s : unitInterval, γ s ∈ U)
    (hγ : γ.IsPiecewiseC1)
    (hJ : ∀ s : unitInterval,
      ProbabilityCurrentContinuity.current m ℏ q (fun p => A p.2) (fun p => ψ p.2)
        (0, γ s) = 0) :
    letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩
    ∃ η : Path (Complex.arg (ψ x₀) : AddCircle (2 * Real.pi))
        (Complex.arg (ψ x₀) : AddCircle (2 * Real.pi)),
      (∀ s : unitInterval, η s = (Complex.arg (ψ (γ s)) : AddCircle (2 * Real.pi))) ∧
      let w : ℤ := AddCircle.windingNumber (.of (.mk η))
      curveIntegral (fun x => ∑ j, A x j •
        (ContinuousLinearMap.proj j : (Fin d → ℝ) →L[ℝ] ℝ)) γ =
        (2 * Real.pi * ℏ / q) * (w : ℝ) ∧
      ∀ hd₃ : d = 3,
        let toThree : (Fin d → ℝ) → Fin 3 → ℝ :=
          fun x j => x (Fin.cast hd₃.symm j)
        ∀ (V : Set (Fin 3 → ℝ)) (A' : (Fin 3 → ℝ) → Fin 3 → ℝ),
          IsOpen V → (∀ x ∈ U, toThree x ∈ V) → ContDiffOn ℝ 1 A' V →
          (∀ x ∈ U, ∀ j : Fin 3, A' (toThree x) j = A x (Fin.cast hd₃.symm j)) →
          ∀ (N : ℕ) (r : Fin N → ℝ × ℝ → Fin 3 → ℝ),
            FluxoidQuantization.Spans (fun s => toThree (γ.extend s)) V N r →
            FluxoidQuantization.surfaceFlux A' N r = (2 * Real.pi * ℏ / q) * (w : ℝ)

end WantedExt.Physics
