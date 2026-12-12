/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.AstrophysicalFluids.Common
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Bruns–Poincaré non-integrability of the three-body problem -/

open MeasureTheory

namespace WantedExt.Physics.CelestialMechanics

open Real WantedExt.Physics.AstrophysicalFluids

@[expose] public section

/-- The coordinates of a three-body phase point `(q, v, t)` (positions, velocities, time) as a
valuation of the variables `(Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Unit`: `qᵢⱼ`, `vᵢⱼ` and `t`. -/
def cmPhaseCoords (q v : Fin 3 → fluidE3) (t : ℝ) :
    (Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Unit → ℝ :=
  Sum.elim (fun ij => q ij.1 ij.2) (Sum.elim (fun ij => v ij.1 ij.2) (fun _ => t))

/-- The ten classical integrals of the three-body problem at `(q, v, t)`: energy
`½∑mᵢ|vᵢ|² - U(q)`, the three components of linear momentum `P = ∑ mᵢvᵢ`, the three
centre-of-mass integrals `∑ mᵢqᵢ - tP`, and the three components of angular momentum
`∑ mᵢ qᵢ × vᵢ`. -/
noncomputable def cmClassicalIntegrals (G : ℝ) (m : Fin 3 → ℝ) (q v : Fin 3 → fluidE3)
    (t : ℝ) : Fin 10 → ℝ :=
  let P : fluidE3 := ∑ i, m i • v i
  let K : fluidE3 := ∑ i, m i • q i - t • P
  let C : fluidE3 := cmAngularMomentum m q v
  ![cmKinetic m v - cmForceFunction G m q, P 0, P 1, P 2, K 0, K 1, K 2, C 0, C 1, C 2]

end

/-- **Bruns–Poincaré non-integrability.**

* (Bruns, polynomial integrals) Let `G > 0` and `m₁, m₂, m₃ > 0`. The ten classical integrals
  (`cmClassicalIntegrals`) are algebraically independent on the collision-free phase space, and
  every first integral of the three-body problem that is a polynomial in positions, velocities
  and time is algebraically dependent on them: some nonzero polynomial relation holds between it
  and the ten classical integrals.
* (Poincaré) Let `n ≥ 2`, `D ⊆ ℝⁿ` open and connected, and `H(I, φ, μ)` real-analytic on
  `D × ℝⁿ × (-μ₀, μ₀)`, `2π`-periodic in each angle, with `H₀ = H(·, ·, 0)` independent of `φ`
  and `det ∂²H₀/∂I² ≠ 0` on `D`; let `H₁ = ∂_μH|_{μ=0}` have Fourier coefficients `H₁ₖ(I)`. Call
  `I ∈ D` a Poincaré point if there are `n - 1` linearly independent `kₛ ∈ ℤⁿ` with
  `kₛ · ∂_I H₀(I) = 0` and `H₁ₖₛ(I) ≠ 0`. If the Poincaré points are dense in `D`, there is no
  first integral `F` of `H_μ` (vanishing Poisson bracket for all small `μ`), real-analytic on the
  same domain and `2π`-periodic in the angles, whose `μ = 0` term is functionally independent of
  `H₀` at some point.

Poincaré's corollary for the planar circular restricted problem is not stated here.

Sources: H. Bruns, "Über die Integrale des Vielkörper-Problems", Acta Mathematica 11 (1887),
25–96; E. Julliard-Tosel, "Bruns' theorem: the proof and some generalizations", Celestial
Mechanics and Dynamical Astronomy 76 (2000), 241–281; H. Poincaré, "Sur le problème des trois
corps et les équations de la dynamique", Acta Mathematica 13 (1890), 1–270; V. V. Kozlov,
"Integrability and non-integrability in Hamiltonian mechanics", Russian Mathematical Surveys
38:1 (1983), 1–76, doi:10.1070/RM1983v038n01ABEH003330. -/
public theorem_wanted bruns_poincare_nonintegrability :
    -- Bruns
    (∀ (G : ℝ) (m : Fin 3 → ℝ), 0 < G → (∀ i, 0 < m i) →
      let NoColl : (Fin 3 → fluidE3) → Prop := fun q => ∀ i j, i ≠ j → q i ≠ q j
      (∀ R : MvPolynomial (Fin 10) ℝ,
        (∀ q v t, NoColl q → MvPolynomial.eval (cmClassicalIntegrals G m q v t) R = 0) →
        R = 0) ∧
      ∀ P : MvPolynomial ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3) ⊕ Unit) ℝ,
        (∀ (J : Set ℝ) (q : ℝ → Fin 3 → fluidE3), IsOpen J → IsPreconnected J →
          cmNBodySolves G m q J → ∀ t₁ ∈ J, ∀ t₂ ∈ J,
            MvPolynomial.eval (cmPhaseCoords (q t₁) (fun i => deriv (fun s => q s i) t₁) t₁) P =
              MvPolynomial.eval
                (cmPhaseCoords (q t₂) (fun i => deriv (fun s => q s i) t₂) t₂) P) →
        ∃ R : MvPolynomial (Fin 11) ℝ, R ≠ 0 ∧ ∀ q v t, NoColl q →
          MvPolynomial.eval
            (Fin.cons (MvPolynomial.eval (cmPhaseCoords q v t) P)
              (cmClassicalIntegrals G m q v t)) R = 0) ∧
    -- Poincaré
    (∀ (n : ℕ) (D : Set (Fin n → ℝ)) (μ₀ : ℝ) (H : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ),
      2 ≤ n → IsOpen D → IsConnected D → 0 < μ₀ →
      let Dom : Set ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) := D ×ˢ Set.univ ×ˢ Set.Ioo (-μ₀) μ₀
      let Per : ((Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ) → Prop := fun K =>
        ∀ I φ μ (j : Fin n), K I (φ + (2 * π) • Pi.single j 1) μ = K I φ μ
      AnalyticOnNhd ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => H z.1 z.2.1 z.2.2) Dom →
      Per H → (∀ I φ φ', H I φ 0 = H I φ' 0) →
      let H₀ : (Fin n → ℝ) → ℝ := fun I => H I 0 0
      (∀ I ∈ D, (Matrix.of fun i j : Fin n =>
        fderiv ℝ (fun I' => fderiv ℝ H₀ I' (Pi.single j 1)) I (Pi.single i 1)).det ≠ 0) →
      let H₁ : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun I φ => deriv (fun μ => H I φ μ) 0
      let H₁k : (Fin n → ℤ) → (Fin n → ℝ) → ℂ := fun k I =>
        ((2 * π) ^ n)⁻¹ * ∫ φ in Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) (2 * π)),
          (H₁ I φ : ℂ) * Complex.exp (-(Complex.I * ((∑ j, (k j : ℝ) * φ j : ℝ) : ℂ)))
      let IsPoincare : (Fin n → ℝ) → Prop := fun I =>
        ∃ k : Fin (n - 1) → Fin n → ℤ,
          LinearIndependent ℝ (fun s => fun j => (k s j : ℝ)) ∧
          ∀ s, (∑ j, (k s j : ℝ) * fderiv ℝ H₀ I (Pi.single j 1)) = 0 ∧ H₁k (k s) I ≠ 0
      D ⊆ closure {I ∈ D | IsPoincare I} →
      ¬ ∃ F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ → ℝ,
        AnalyticOnNhd ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) × ℝ => F z.1 z.2.1 z.2.2) Dom ∧
        Per F ∧
        (∀ μ ∈ Set.Ioo (-μ₀) μ₀, ∀ I ∈ D, ∀ φ,
          ∑ j, (fderiv ℝ (fun I' => H I' φ μ) I (Pi.single j 1) *
              fderiv ℝ (fun φ' => F I φ' μ) φ (Pi.single j 1) -
            fderiv ℝ (fun φ' => H I φ' μ) φ (Pi.single j 1) *
              fderiv ℝ (fun I' => F I' φ μ) I (Pi.single j 1)) = 0) ∧
        ∃ I ∈ D, ∃ φ, LinearIndependent ℝ
          ![fderiv ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) => H z.1 z.2 0) (I, φ),
            fderiv ℝ (fun z : (Fin n → ℝ) × (Fin n → ℝ) => F z.1 z.2 0) (I, φ)])

end WantedExt.Physics.CelestialMechanics
