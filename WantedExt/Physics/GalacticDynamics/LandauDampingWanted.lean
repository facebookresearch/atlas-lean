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
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Nonlinear Landau damping (Mouhot–Villani) -/

open MeasureTheory Set
open scoped ContDiff

namespace WantedExt.Physics.GalacticDynamics

@[expose] public section

/-- Euclidean norm `|η| = √(Σᵢ ηᵢ²)` on `ℝᵈ`, written in coordinates `Fin d → ℝ`. -/
noncomputable def galEuclidNorm {d : ℕ} (η : Fin d → ℝ) : ℝ :=
  Real.sqrt (∑ i, η i ^ 2)

/-- Fundamental cell `[0, 1)ᵈ` of the unit torus `𝕋ᵈ = ℝᵈ/ℤᵈ`. -/
def galUnitCell (d : ℕ) : Set (Fin d → ℝ) :=
  univ.pi fun _ => Ico 0 1

/-- Phase-space Fourier transform
`h̃(k, η) = ∫_{𝕋ᵈ} ∫_{ℝᵈ} e^{-2πi(k·x + η·v)} h(x, v) dv dx`, `k ∈ ℤᵈ`, `η ∈ ℝᵈ`. -/
noncomputable def galPhaseFourier {d : ℕ} (h : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (k : Fin d → ℤ) (η : Fin d → ℝ) : ℂ :=
  ∫ x in galUnitCell d, ∫ v, Complex.exp (-(2 * Real.pi * Complex.I) *
    ((∑ i, ((k i : ℝ) * x i + η i * v i) : ℝ) : ℂ)) * h x v

/-- Analytic norm `‖h‖_{λ,μ} = Σ_{k ∈ ℤᵈ} ∫ |h̃(k, η)| e^{2πλ|η|} e^{2πμ|k|} dη`. -/
noncomputable def galAnalyticNorm {d : ℕ} (lam mu : ℝ)
    (h : (Fin d → ℝ) → (Fin d → ℝ) → ℝ) : ℝ :=
  ∑' k : Fin d → ℤ, ∫ η, ‖galPhaseFourier h k η‖ * Real.exp (2 * Real.pi * lam * galEuclidNorm η) *
    Real.exp (2 * Real.pi * mu * galEuclidNorm (fun i => (k i : ℝ)))

/-- Velocity Fourier transform `f̃⁰(η) = ∫ e^{-2πi η·v} f⁰(v) dv`. -/
noncomputable def galVelocityFourier {d : ℕ} (f₀ : (Fin d → ℝ) → ℝ) (η : Fin d → ℝ) : ℂ :=
  ∫ v, Complex.exp (-(2 * Real.pi * Complex.I) * ((∑ i, η i * v i : ℝ) : ℂ)) * f₀ v

/-- Torus Fourier coefficient `Ŵ(k) = ∫_{𝕋ᵈ} e^{-2πi k·x} W(x) dx`. -/
noncomputable def galTorusFourier {d : ℕ} (W : (Fin d → ℝ) → ℝ) (k : Fin d → ℤ) : ℂ :=
  ∫ x in galUnitCell d, Complex.exp (-(2 * Real.pi * Complex.I) *
    ((∑ i, (k i : ℝ) * x i : ℝ) : ℂ)) * W x

/-- Mouhot–Villani Penrose function
`L(ξ, k) = -4π² Ŵ(k) ∫₀^∞ e^{2π ξ* |k| t} |k|² t f̃⁰(kt) dt`. -/
noncomputable def galPenroseFunction {d : ℕ} (W f₀ : (Fin d → ℝ) → ℝ) (ξ : ℂ)
    (k : Fin d → ℤ) : ℂ :=
  -(4 * (Real.pi : ℂ) ^ 2) * galTorusFourier W k *
    ∫ t in Ioi (0 : ℝ), Complex.exp (2 * Real.pi * (starRingEnd ℂ) ξ *
        (galEuclidNorm (fun i => (k i : ℝ)) * t : ℝ)) *
      ((galEuclidNorm (fun i => (k i : ℝ)) ^ 2 * t : ℝ) : ℂ) *
      galVelocityFourier f₀ (fun i => (k i : ℝ) * t)

/-- Spatial density `ρ(t, x) = ∫ f(t, x, v) dv`. -/
noncomputable def galVlasovDensity {d : ℕ}
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ v, f t x v

/-- Torus convolution `(W * ρ)(x) = ∫_{𝕋ᵈ} W(x - y) ρ(y) dy`. -/
noncomputable def galTorusConv {d : ℕ} (W ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∫ y in galUnitCell d, W (x - y) * ρ y

/-- Global classical solution of `∂ₜf + v·∇ₓf - ∇(W * ρ)·∇ᵥf = 0` on `ℝ × 𝕋ᵈ × ℝᵈ`: `f` is
`ℤᵈ`-periodic in `x`, `C¹` jointly, and satisfies the equation everywhere. -/
def galIsVlasovSolution {d : ℕ} (W : (Fin d → ℝ) → ℝ)
    (f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ (t : ℝ) (x v : Fin d → ℝ) (n : Fin d → ℤ), f t (x + fun i => (n i : ℝ)) v = f t x v) ∧
  ContDiff ℝ 1 (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) => f p.1 p.2.1 p.2.2) ∧
  ∀ (t : ℝ) (x v : Fin d → ℝ), deriv (fun s => f s x v) t +
    ∑ i, v i * fderiv ℝ (fun y => f t y v) x (Pi.single i 1) -
    ∑ i, fderiv ℝ (galTorusConv W (galVlasovDensity f t)) x (Pi.single i 1) *
      fderiv ℝ (fun w => f t x w) v (Pi.single i 1) = 0

end

/-- **Mouhot–Villani theorem.** On `𝕋ᵈ` let the periodic interaction `W` satisfy
`|Ŵ(k)| ≤ C_W |k|⁻²` (Coulomb and Newton), and let the homogeneous equilibrium `f⁰(v)` be smooth
with `Σₙ λⁿ/n! ‖∇ⁿf⁰‖_{L¹} ≤ C₀`, `|f̃⁰(η)| ≤ C₀ e^{-2πλ|η|}`, and the stability condition (L):
`|1 - L(ξ, k)| ≥ κ` for `Re ξ < λ`, `k ≠ 0`. Then for `0 < λ' < λ`, `0 < μ' < μ`, `β > 0` there is
`ε > 0` such that every periodic initial datum `fᵢ` with
`‖fᵢ - f⁰‖_{λ,μ} + ∫∫ |fᵢ - f⁰| e^{β|v|} ≤ ε` launches a global classical solution and
homogeneous profiles `f_{±∞}(v)` with, as `t → ±∞`, `‖f(t, x + vt, v) - f_{±∞}(v)‖_{λ',μ'}`,
`|∇(W * ρ)(t)|` and `|ρ(t) - ∫ f_{±∞} dv|` all `O(e^{-2πλ'|t|})`. A box of side `L` reduces to
the unit torus by rescaling.

Sources: C. Mouhot and C. Villani, "On Landau damping", Acta Math. 207 (2011), 29–201, main
theorem, <https://doi.org/10.1007/s11511-011-0068-9>; J. Binney and S. Tremaine, *Galactic
Dynamics*, 2nd ed. (Princeton University Press, 2008), Section 5.2. -/
public theorem_wanted mouhot_villani_landau_damping (d : ℕ) (hd : 1 ≤ d)
    (W : (Fin d → ℝ) → ℝ) (hWper : ∀ (x : Fin d → ℝ) (n : Fin d → ℤ),
      W (x + fun i => (n i : ℝ)) = W x)
    (CW : ℝ) (hW : ∀ k : Fin d → ℤ, k ≠ 0 →
      ‖galTorusFourier W k‖ ≤ CW / galEuclidNorm (fun i => (k i : ℝ)) ^ 2)
    (f₀ : (Fin d → ℝ) → ℝ) (hf₀ : ContDiff ℝ ∞ f₀) (hf₀int : Integrable f₀)
    (C₀ lam κ : ℝ) (hlam : 0 < lam)
    (hκ : 0 < κ)
    (hana : Summable (fun n : ℕ => lam ^ n / n.factorial * ∫ v, ‖iteratedFDeriv ℝ n f₀ v‖) ∧
      ∑' n : ℕ, lam ^ n / n.factorial * ∫ v, ‖iteratedFDeriv ℝ n f₀ v‖ ≤ C₀)
    (hdecay : ∀ η, ‖galVelocityFourier f₀ η‖ ≤
      C₀ * Real.exp (-(2 * Real.pi * lam * galEuclidNorm η)))
    (hL : ∀ (ξ : ℂ) (k : Fin d → ℤ), ξ.re < lam → k ≠ 0 →
      κ ≤ ‖1 - galPenroseFunction W f₀ ξ k‖) :
    ∀ lam' mu mu' β : ℝ, 0 < lam' → lam' < lam → 0 < mu' → mu' < mu → 0 < β →
      ∃ ε : ℝ, 0 < ε ∧ ∀ fᵢ : (Fin d → ℝ) → (Fin d → ℝ) → ℝ,
        ContDiff ℝ ∞ (fun p : (Fin d → ℝ) × (Fin d → ℝ) => fᵢ p.1 p.2) →
        (∀ (x v : Fin d → ℝ) (n : Fin d → ℤ), fᵢ (x + fun i => (n i : ℝ)) v = fᵢ x v) →
        galAnalyticNorm lam mu (fun x v => fᵢ x v - f₀ v) +
          (∫ x in galUnitCell d, ∫ v, |fᵢ x v - f₀ v| * Real.exp (β * galEuclidNorm v)) ≤ ε →
        ∃ f : ℝ → (Fin d → ℝ) → (Fin d → ℝ) → ℝ, galIsVlasovSolution W f ∧ f 0 = fᵢ ∧
          ∃ (fp fm : (Fin d → ℝ) → ℝ) (C : ℝ), Integrable fp ∧ Integrable fm ∧ ∀ t : ℝ,
            (0 ≤ t → galAnalyticNorm lam' mu' (fun x v => f t (x + t • v) v - fp v) ≤
              C * Real.exp (-(2 * Real.pi * lam' * t))) ∧
            (t ≤ 0 → galAnalyticNorm lam' mu' (fun x v => f t (x + t • v) v - fm v) ≤
              C * Real.exp (2 * Real.pi * lam' * t)) ∧
            (∀ (x : Fin d → ℝ) (i : Fin d),
              |fderiv ℝ (galTorusConv W (galVlasovDensity f t)) x (Pi.single i 1)| ≤
                C * Real.exp (-(2 * Real.pi * lam' * |t|))) ∧
            (0 ≤ t → ∀ x, |galVlasovDensity f t x - ∫ v, fp v| ≤
              C * Real.exp (-(2 * Real.pi * lam' * t))) ∧
            (t ≤ 0 → ∀ x, |galVlasovDensity f t x - ∫ v, fm v| ≤
              C * Real.exp (2 * Real.pi * lam' * t))

end WantedExt.Physics.GalacticDynamics
