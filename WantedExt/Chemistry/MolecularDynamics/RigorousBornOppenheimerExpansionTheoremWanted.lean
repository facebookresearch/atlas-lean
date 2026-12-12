/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Domains.Chemistry.MolecularDynamics.MolecularDynamicsModels

/-!
# Klein–Martinez–Seiler–Wang Born–Oppenheimer expansion theorem

Near a nondegenerate minimum `x₀` of an isolated electronic level `λ(x)`, the low-lying
eigenvalues of `H(h) = -h² Δ_x ⊗ 1 + H_e(x)` are `λ(x₀) + h eₖ` plus corrections with a complete
asymptotic expansion in powers of `h^{1/2}`, where `eₖ` are the eigenvalues of the harmonic
oscillator `K = -Δ_y + ½ ⟨y, A y⟩`, `A = ∇² λ(x₀)`.

## Conventions

* Nuclear coordinates are mass-scaled, `x_A = (M_A / M)^{1/2} R_A`, in atomic units, and
  `h² = mₑ / (2M)` for a reference nuclear mass `M`; nothing below depends on this physical
  interpretation of `h > 0`.
* `L²(ℝⁿ; 𝓗ₑ)` is `Lp 𝓗ₑ 2 volume` on `Fin n → ℝ`; `H(h)` is the self-adjoint realization of
  `-h² Δ + H_e(x)` from smooth `𝓗ₑ`-valued functions of bounded support with `f(x) ∈ dom H_e(x)`.
* Hypothesis (H1) is encoded as: near every point, a strongly continuous family of unitaries
  `U(x)` of `𝓗ₑ` (the coordinate changes, e.g. Hunziker's distortion) conjugates `H_e(x)` to a
  family `K(x)` with common domain, a Banach space `𝒟` continuously embedded in `𝓗ₑ`, that is
  `C^∞` into the bounded operators `𝒟 → 𝓗ₑ`. As for Hunziker's distortion, the inverse
  coordinate change is differentiable on `ι(𝒟)` with `C^∞` generators: for `v ∈ 𝒟`,
  `x ↦ U(x)⁻¹ (ι v)` is differentiable and `U(x) ∂ⱼ (U(·)⁻¹ ι v)(x) = Aⱼ(x) v` with each
  `Aⱼ : ℝⁿ → (𝒟 →L[ℂ] 𝓗ₑ)` of class `C^∞` (for the distortion, `Aⱼ` is a first-order
  differential operator in the electronic variables). Strong continuity of `U` alone would be
  weaker than this. Neither the undistorted eigenprojector nor `x ↦ H_e(x) f(x)` is assumed
  smooth: Coulomb cusps make them only finitely differentiable.
* `λ` is assumed `C²` at `x₀`, so its Hessian `A` is a genuine second derivative.
* "Exactly one eigenvalue counted with multiplicity" is stated as: the spectrum of `H(h)` in the
  window is a single eigenvalue with one-dimensional eigenspace.
* The accompanying Born–Oppenheimer form of the eigenfunction is not formalized here.

## Sources

* M. Klein, A. Martinez, R. Seiler and X. P. Wang, *On the Born-Oppenheimer expansion for
  polyatomic molecules*, Communications in Mathematical Physics 143 (1992) 607–639,
  https://doi.org/10.1007/bf02099269.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Chemistry.MolecularDynamics

open scoped Classical

open Domains.Chemistry.MolecularDynamics

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-- Smooth functions `ℝⁿ → F` that vanish outside a ball (for the sup norm, equivalently any
norm). -/
def smoothBoundedSupportFn (n : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Set ((Fin n → ℝ) → F) :=
  {f | (∀ k : ℕ, ContDiff ℝ k f) ∧ ∃ r : ℝ, ∀ x, r < ‖x‖ → f x = 0}

/-- The Laplacian `Δ f (x) = ∑_c ∂_c² f (x)` on `ℝⁿ`. -/
def laplacianRn {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin n → ℝ) → F) (x : Fin n → ℝ) : F :=
  ∑ c, secondPartial f (Pi.single c (1 : ℝ)) x

/-- `H` is the self-adjoint realization of the fibred operator `-h² Δ_x ⊗ 1 + H_e(x)` on
`L²(ℝⁿ; 𝓗ₑ)`, from smooth functions `f` of bounded support with values `f(x) ∈ dom H_e(x)` such
that `x ↦ H_e(x) f(x)` is continuous; it then also has bounded support, so both terms of the
expression are square integrable. For Coulomb molecules every `f ∈ C_c^∞(ℝⁿ; H²)` qualifies. -/
def IsFibredSchrodinger {n : ℕ} {𝓗e : Type} [NormedAddCommGroup 𝓗e] [InnerProductSpace ℂ 𝓗e]
    [CompleteSpace 𝓗e] (He : (Fin n → ℝ) → 𝓗e →ₗ.[ℂ] 𝓗e) (h : ℝ)
    (H : Lp 𝓗e 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ] Lp 𝓗e 2 (volume : Measure (Fin n → ℝ))) :
    Prop :=
  IsSelfAdjointRealization volume
    {f | f ∈ smoothBoundedSupportFn n 𝓗e ∧ (∀ x, f x ∈ (He x).domain) ∧
      Continuous (fun x => if hx : f x ∈ (He x).domain then He x ⟨f x, hx⟩ else 0)}
    (fun f x => (-(h ^ 2)) • laplacianRn f x +
      if hx : f x ∈ (He x).domain then He x ⟨f x, hx⟩ else 0) H

/-- `K` is the self-adjoint harmonic oscillator `-Δ_y + ½ ⟨y, A y⟩` on `L²(ℝⁿ)`. -/
def IsHarmonicOscillator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (K : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ))) :
    Prop :=
  IsSelfAdjointRealization volume (smoothBoundedSupportFn n ℂ)
    (fun f y => -laplacianRn f y + (((1 / 2 : ℝ) * ∑ i, ∑ j, y i * A i j * y j : ℝ) : ℂ) * f y) K

/-- Hypothesis (H1): near every `x₀`, the family `H_e(x)` is unitarily equivalent, through a
strongly continuous family of unitaries `U(x)`, to a family `K(x)` with common domain `𝒟`
(continuously embedded by `ι`) that is `C^∞` from `ℝⁿ` to the bounded operators `𝒟 → 𝓗ₑ`.
The coordinate changes are smooth in the sense of Hunziker's distortion: for `v ∈ 𝒟`, the map
`x ↦ U(x)⁻¹ (ι v)` is differentiable, with `U(x) ∂ⱼ (U(·)⁻¹ ι v)(x) = Aⱼ(x) v` for generators
`Aⱼ` that are `C^∞` from `ℝⁿ` to the bounded operators `𝒟 → 𝓗ₑ`. -/
def IsLocallySmoothFamily {n : ℕ} {𝓗e : Type} [NormedAddCommGroup 𝓗e]
    [InnerProductSpace ℂ 𝓗e] (He : (Fin n → ℝ) → 𝓗e →ₗ.[ℂ] 𝓗e) : Prop :=
  ∀ x₀ : Fin n → ℝ, ∃ O : Set (Fin n → ℝ), IsOpen O ∧ x₀ ∈ O ∧
    ∃ (𝒟 : Type) (_ : NormedAddCommGroup 𝒟) (_ : NormedSpace ℂ 𝒟) (ι : 𝒟 →L[ℂ] 𝓗e),
      Function.Injective ι ∧
      ∃ (U : (Fin n → ℝ) → 𝓗e ≃ₗᵢ[ℂ] 𝓗e) (K : (Fin n → ℝ) → 𝒟 →L[ℂ] 𝓗e),
        (∀ φ : 𝓗e, ContinuousOn (fun x => U x φ) O) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) K O ∧
        (∃ Agen : Fin n → (Fin n → ℝ) → 𝒟 →L[ℂ] 𝓗e,
          (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (Agen j) O) ∧
          ∀ (v : 𝒟), ∀ x ∈ O, DifferentiableAt ℝ (fun y => (U y).symm (ι v)) x ∧
            ∀ j, U x (fderiv ℝ (fun y => (U y).symm (ι v)) x (Pi.single j 1)) = Agen j x v) ∧
        ∀ x ∈ O, (∀ φ : 𝓗e, φ ∈ (He x).domain ↔ U x φ ∈ Set.range ι) ∧
          ∀ (φ : (He x).domain) (d : 𝒟), ι d = U x φ → U x (He x φ) = K x d

/-- **Klein–Martinez–Seiler–Wang.** Let `H_e(x)`, `x ∈ ℝⁿ`, be self-adjoint operators on `𝓗ₑ`,
bounded below uniformly in `x`, satisfying (H1) smoothness; (H2) on an open `Ω ∋ x₀`,
`λ(x) = inf σ(H_e(x))` is a simple eigenvalue with the rest of the spectrum in
`[λ(x) + g, ∞)`; (H3) `λ` has a unique minimum on `Ω` at `x₀` with positive definite Hessian
`A`, `inf_{Ω \ N} λ > λ(x₀)` for every neighbourhood `N` of `x₀`, and
`inf_{x ∉ Ω} inf σ(H_e(x)) > λ(x₀)`. Let `e` be a simple eigenvalue of
`K = -Δ_y + ½ ⟨y, A y⟩` and `0 < δ` less than its distance to the rest of `σ(K)`. Then for all
small `h > 0` the window `(λ(x₀) + h(e - δ), λ(x₀) + h(e + δ))` contains exactly one eigenvalue
`E(h)` of `H(h) = -h² Δ ⊗ 1 + H_e(x)`, counted with multiplicity, and there are real `a_j` with
`E(h) = λ(x₀) + h e + ∑_{3 ≤ j ≤ J} a_j h^{j/2} + O(h^{(J+1)/2})` for every `J`.

Sources: M. Klein, A. Martinez, R. Seiler and X. P. Wang, *On the Born-Oppenheimer expansion
for polyatomic molecules*, Communications in Mathematical Physics 143 (1992) 607–639,
https://doi.org/10.1007/bf02099269. -/
public theorem_wanted born_oppenheimer_expansion {n : ℕ} {𝓗e : Type} [NormedAddCommGroup 𝓗e]
    [InnerProductSpace ℂ 𝓗e] [CompleteSpace 𝓗e] (He : (Fin n → ℝ) → 𝓗e →ₗ.[ℂ] 𝓗e)
    (hHe : ∀ x, IsSelfAdjoint (He x))
    (hbelow : ∃ c : ℝ, ∀ x (ψ : (He x).domain),
      c * ‖(ψ : 𝓗e)‖ ^ 2 ≤ (⟪(ψ : 𝓗e), He x ψ⟫_ℂ).re)
    (hH1 : IsLocallySmoothFamily He)
    (Ω : Set (Fin n → ℝ)) (hΩ : IsOpen Ω) (x₀ : Fin n → ℝ) (hx₀ : x₀ ∈ Ω)
    (lam : (Fin n → ℝ) → ℝ) (g : ℝ) (hg : 0 < g)
    (hH2 : ∀ x ∈ Ω, IsGLB (relSpectrum (He x) ⊤) (lam x) ∧
      lam x ∈ relSpectrum (He x) ⊤ ∧
      Module.finrank ℂ (relEigenspace (He x) ⊤ (lam x)) = 1 ∧
      ∀ E ∈ relSpectrum (He x) ⊤, E ≠ lam x → lam x + g ≤ E)
    (hmin : ∀ x ∈ Ω, x ≠ x₀ → lam x₀ < lam x) (hlam2 : ContDiffAt ℝ 2 lam x₀)
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, A i j =
      fderiv ℝ (fun y => fderiv ℝ lam y (Pi.single j 1)) x₀ (Pi.single i 1))
    (hApos : A.PosDef)
    (hconf : ∀ N ∈ 𝓝 x₀, ∃ ε > 0, ∀ x ∈ Ω \ N, lam x₀ + ε ≤ lam x)
    (hout : ∃ ε > 0, ∀ x ∉ Ω, ∀ E ∈ relSpectrum (He x) ⊤, lam x₀ + ε ≤ E)
    (Hh : ℝ → Lp 𝓗e 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ]
      Lp 𝓗e 2 (volume : Measure (Fin n → ℝ)))
    (hHh : ∀ h, 0 < h → IsFibredSchrodinger He h (Hh h))
    (K : Lp ℂ 2 (volume : Measure (Fin n → ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (Fin n → ℝ)))
    (hK : IsHarmonicOscillator A K)
    (e : ℝ) (he : e ∈ relDiscreteSpectrum K ⊤)
    (hesimple : Module.finrank ℂ (relEigenspace K ⊤ e) = 1)
    (δ : ℝ) (hδ : 0 < δ) (hδgap : ∀ e' ∈ relSpectrum K ⊤, e' ≠ e → δ < |e' - e|) :
    ∃ h₀ > 0, ∃ Eh : ℝ → ℝ,
      (∀ h, 0 < h → h < h₀ →
        relSpectrum (Hh h) ⊤ ∩ Set.Ioo (lam x₀ + h * (e - δ)) (lam x₀ + h * (e + δ)) =
          {Eh h} ∧
        Module.finrank ℂ (relEigenspace (Hh h) ⊤ (Eh h)) = 1) ∧
      ∃ a : ℕ → ℝ, ∀ J : ℕ, ∃ C : ℝ, ∀ h, 0 < h → h < h₀ →
        |Eh h - (lam x₀ + h * e + ∑ j ∈ Finset.Icc 3 J, a j * h ^ ((j : ℝ) / 2))| ≤
          C * h ^ (((J : ℝ) + 1) / 2)

end WantedExt.Chemistry.MolecularDynamics
