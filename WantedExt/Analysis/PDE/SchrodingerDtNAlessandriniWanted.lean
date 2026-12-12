/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Schrödinger Dirichlet-to-Neumann map and Alessandrini identity

Boundary data are represented weakly: two `H¹(U)` functions have the same boundary trace when their
difference lies in `H¹₀(U)`. This is the quotient realization of `H¹/²(∂U)` on a bounded Lipschitz
domain and avoids requiring a pointwise trace operator. A bounded bilinear form on these
representatives, invariant under `H¹₀(U)` changes, equivalently represents a bounded operator from
`H¹/²(∂U)` to its dual `H⁻¹/²(∂U)`.

For a bounded real potential `q`, the weak Schrödinger equation is the repository's divergence-form
weak equation with principal coefficient `δⁱʲ`, zero first-order coefficient and zeroth-order
coefficient `q`, hence `(-Δ + q)u = 0`.

## Reference

* G. Uhlmann, “Electrical impedance tomography and Calderón's problem”, *Inverse Problems* 25
  (2009), 123011, §5, equations (36)–(37), for the Schrödinger Cauchy data and Dirichlet-to-Neumann
  map, and §6.1, equation (38), for the integral identity,
  <https://doi.org/10.1088/0266-5611/25/12/123011>.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.PDE.SchrodingerDtNAlessandrini

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain

/-- `Du` is a chosen weak gradient of `u` on `U`, with every component in `L²(U)`. -/
def IsWeakGradient {d : ℕ} (U : Set (E d)) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : Prop :=
  ∀ i, MemLp (Du i) 2 (volume.restrict U) ∧ IsWeakPartialDerivOn U i u (Du i)

/-- The `H¹(U)` size of a function with a chosen weak gradient, using the sum of its `L²` norms. -/
def h1Size {d : ℕ} (U : Set (E d)) (u : E d → ℝ) (Du : Fin d → E d → ℝ) : ℝ :=
  (eLpNorm u 2 (volume.restrict U)).toReal +
    ∑ i, (eLpNorm (Du i) 2 (volume.restrict U)).toReal

/-- Two `H¹(U)` representatives have the same boundary trace when their difference lies in
`H¹₀(U)`. On a Lipschitz domain this is equality in the quotient realization
`H¹(U) / H¹₀(U) ≃ H¹/²(∂U)`. -/
def SameBoundaryTrace {d : ℕ} (U : Set (E d)) (u v : E d → ℝ) : Prop :=
  MemH10On U (u - v)

/-- The quotient norm of a boundary trace represented by `f ∈ H¹(U)`: the infimum of the `H¹`
sizes of all representatives with the same trace. On a bounded Lipschitz domain this is an
equivalent norm on `H¹/²(∂U)`. -/
def boundaryTraceNorm {d : ℕ} (U : Set (E d)) (f : E d → ℝ) : ℝ :=
  sInf {r | ∃ u Du, MemH1On U u ∧ IsWeakGradient U u Du ∧ SameBoundaryTrace U u f ∧
    r = h1Size U u Du}

/-- A weak solution of `(-Δ + q)u = 0` on `U`, using the repository's divergence-form weak-solution
notion. Boundary data are imposed separately with `SameBoundaryTrace`. -/
def IsSchrodingerWeakSolution {d : ℕ} (U : Set (E d)) (q u : E d → ℝ) : Prop :=
  IsWeakSolutionOn U laplacianCoeff 0 q 0 u

/-- Zero is not a Dirichlet eigenvalue of `-Δ + q`: every weak solution in `H¹₀(U)` is zero almost
everywhere. -/
def NoZeroDirichletEigenvalue {d : ℕ} (U : Set (E d)) (q : E d → ℝ) : Prop :=
  ∀ u, MemH10On U u → IsSchrodingerWeakSolution U q u →
    u =ᵐ[volume.restrict U] 0

/-- The weak Schrödinger bilinear form
`∫_U (∇u · ∇w + q u w)`, for chosen weak gradients. -/
def schrodingerForm {d : ℕ} (U : Set (E d)) (q u : E d → ℝ)
    (Du : Fin d → E d → ℝ) (w : E d → ℝ) (Dw : Fin d → E d → ℝ) : ℝ :=
  ∫ x in U, (∑ i, Du i x * Dw i x) + q x * u x * w x

/-- **Weak Schrödinger Dirichlet-to-Neumann map.** This structure presents
`Λ_q : H¹/²(∂U) → H⁻¹/²(∂U)` as its bounded bilinear pairing on `H¹(U)` representatives. The
pairing is bilinear, invariant under changing either representative by `H¹₀(U)`, bounded in the
quotient trace norm, and symmetric. It also records unique weak solvability for every represented
boundary datum and the weak energy formula
`⟨Λ_q f, g⟩ = ∫_U (∇u_f · ∇w_g + q u_f w_g)`.

This is the weak definition of the Dirichlet-to-Neumann map in G. Uhlmann, “Electrical impedance
tomography and Calderón's problem”, *Inverse Problems* 25 (2009), 123011, §5, equations (36)–(37),
expressed through `H¹(U) / H¹₀(U)` instead of an explicit trace operator. -/
structure WeakSchrodingerDtNMap {d : ℕ} (U : Set (E d)) (q : E d → ℝ) where
  /-- The dual pairing `⟨Λ_q f, g⟩` on `H¹` representatives of boundary traces. -/
  pairing : (E d → ℝ) → (E d → ℝ) → ℝ
  /-- Additivity in the first boundary datum. -/
  map_add_left : ∀ {f g h}, MemH1On U f → MemH1On U g → MemH1On U h →
    pairing (f + g) h = pairing f h + pairing g h
  /-- Homogeneity in the first boundary datum. -/
  map_smul_left : ∀ (a : ℝ) {f g}, MemH1On U f → MemH1On U g →
    pairing (a • f) g = a * pairing f g
  /-- Additivity in the second boundary datum. -/
  map_add_right : ∀ {f g h}, MemH1On U f → MemH1On U g → MemH1On U h →
    pairing f (g + h) = pairing f g + pairing f h
  /-- Homogeneity in the second boundary datum. -/
  map_smul_right : ∀ (a : ℝ) {f g}, MemH1On U f → MemH1On U g →
    pairing f (a • g) = a * pairing f g
  /-- The pairing depends only on the first boundary trace. -/
  congr_left : ∀ {f f' g}, MemH1On U f → MemH1On U f' → MemH1On U g →
    SameBoundaryTrace U f f' → pairing f g = pairing f' g
  /-- The pairing depends only on the second boundary trace. -/
  congr_right : ∀ {f g g'}, MemH1On U f → MemH1On U g → MemH1On U g' →
    SameBoundaryTrace U g g' → pairing f g = pairing f g'
  /-- The pairing is bounded for the quotient norms representing `H¹/²(∂U)`. -/
  bounded : ∃ C ≥ 0, ∀ f g, MemH1On U f → MemH1On U g →
    |pairing f g| ≤ C * boundaryTraceNorm U f * boundaryTraceNorm U g
  /-- The real Schrödinger Dirichlet-to-Neumann pairing is symmetric. -/
  symmetric : ∀ {f g}, MemH1On U f → MemH1On U g → pairing f g = pairing g f
  /-- Every represented boundary datum has a weak Schrödinger solution. -/
  exists_solution : ∀ f, MemH1On U f → ∃ u, IsSchrodingerWeakSolution U q u ∧
    SameBoundaryTrace U u f
  /-- The weak solution with a fixed boundary trace is unique almost everywhere. -/
  unique_solution : ∀ {f u v}, MemH1On U f → IsSchrodingerWeakSolution U q u →
    SameBoundaryTrace U u f → IsSchrodingerWeakSolution U q v → SameBoundaryTrace U v f →
    u =ᵐ[volume.restrict U] v
  /-- Weak definition of the pairing using a solution and any extension of the second trace. -/
  pairing_eq_form : ∀ {f g u w Du Dw}, MemH1On U f → MemH1On U g →
    IsSchrodingerWeakSolution U q u → SameBoundaryTrace U u f → IsWeakGradient U u Du →
    MemH1On U w → IsWeakGradient U w Dw → SameBoundaryTrace U w g →
    pairing f g = schrodingerForm U q u Du w Dw

/-- **The Schrödinger Dirichlet-to-Neumann map.** Let `d ≥ 2` and let `U ⊆ ℝᵈ` be a nonempty,
connected, bounded Lipschitz domain. For a real potential `q ∈ L∞(U)` such that zero is not a
Dirichlet eigenvalue of `-Δ + q`, the Dirichlet problem has a unique weak solution for every
boundary trace and defines a bounded symmetric map `Λ_q : H¹/²(∂U) → H⁻¹/²(∂U)`. It is
represented here by the equivalent weak bilinear form on `H¹(U) / H¹₀(U)`.

Source: G. Uhlmann, “Electrical impedance tomography and Calderón's problem”, *Inverse Problems* 25
(2009), 123011, §5, equations (36)–(37). -/
public def_wanted schrodingerDtNMap (d : ℕ) (_hd : 2 ≤ d) (U : Set (E d))
    (_hU : IsBoundedLipschitzDomain U) (_hne : U.Nonempty) (_hconn : IsConnected U)
    (q : E d → ℝ) (_hq : MemLp q ⊤ (volume.restrict U))
    (_hzero : NoZeroDirichletEigenvalue U q) : WeakSchrodingerDtNMap U q

/-- **Alessandrini identity for Schrödinger Dirichlet-to-Neumann maps.** Let `d ≥ 2` and let
`U ⊆ ℝᵈ` be a nonempty, connected, bounded Lipschitz domain. Let `q₁, q₂ ∈ L∞(U)` be real
potentials such that zero is not a Dirichlet eigenvalue of either `-Δ + qⱼ`. For boundary data
`f₁, f₂ ∈ H¹/²(∂U)`, represented by `H¹(U)` functions, let `u₁, u₂ ∈ H¹(U)` be the corresponding
unique weak solutions of `(-Δ + q₁)u₁ = 0` and `(-Δ + q₂)u₂ = 0`. Then

`⟨(Λ_{q₁} - Λ_{q₂})f₁, f₂⟩ = ∫_U (q₁ - q₂) u₁ u₂`.

The left side uses the bounded symmetric weak maps `schrodingerDtNMap`; `SameBoundaryTrace` states
the boundary conditions without requiring a pointwise trace operator.

Source: G. Uhlmann, “Electrical impedance tomography and Calderón's problem”, *Inverse Problems* 25
(2009), 123011, §6.1, equation (38), together with the Dirichlet-to-Neumann graph in §5,
equations (36)–(37). -/
public theorem_wanted alessandriniIdentity
    (d : ℕ) (hd : 2 ≤ d) (U : Set (E d)) (hU : IsBoundedLipschitzDomain U)
    (hne : U.Nonempty) (hconn : IsConnected U) (q₁ q₂ : E d → ℝ)
    (hq₁ : MemLp q₁ ⊤ (volume.restrict U)) (hq₂ : MemLp q₂ ⊤ (volume.restrict U))
    (hzero₁ : NoZeroDirichletEigenvalue U q₁) (hzero₂ : NoZeroDirichletEigenvalue U q₂)
    (f₁ f₂ u₁ u₂ : E d → ℝ) (hf₁ : MemH1On U f₁) (hf₂ : MemH1On U f₂)
    (hu₁ : IsSchrodingerWeakSolution U q₁ u₁) (hu₂ : IsSchrodingerWeakSolution U q₂ u₂)
    (htrace₁ : SameBoundaryTrace U u₁ f₁) (htrace₂ : SameBoundaryTrace U u₂ f₂) :
    let Λ₁ := ❰schrodingerDtNMap❱ d hd U hU hne hconn q₁ hq₁ hzero₁
    let Λ₂ := ❰schrodingerDtNMap❱ d hd U hU hne hconn q₂ hq₂ hzero₂
    Λ₁.pairing f₁ f₂ - Λ₂.pairing f₁ f₂ =
      ∫ x in U, (q₁ x - q₂ x) * u₁ x * u₂ x

end MathlibExt.Analysis.PDE.SchrodingerDtNAlessandrini
