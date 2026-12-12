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

The weak pairing below is the standard equivalent of Uhlmann's strong definition
`Λ_q f = ∂_ν u|∂U`: Green's identity expresses its dual pairing as the interior Schrödinger energy
form. This module specializes to real-valued potentials because the repository's weak Sobolev
and elliptic-equation infrastructure is real-valued. Uhlmann's bounded-potential hypothesis is
represented by `q ∈ L∞(U)`; the complex-valued extension requires corresponding complex
weak-Sobolev infrastructure.

## Reference

* G. Uhlmann, “Electrical impedance tomography and Calderón's problem”, *Inverse Problems* 25
  (2009), 123011, read in the author's revised copy (2009): §5, equations (36)–(37), for the
  Schrödinger Cauchy data and Dirichlet-to-Neumann map, and §6.1, equation (38), for the integral
  identity, <https://doi.org/10.1088/0266-5611/25/12/123011>.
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
`∫_U (∇u · ∇g + q u g)`, for chosen weak gradients. -/
def schrodingerForm {d : ℕ} (U : Set (E d)) (q u : E d → ℝ)
    (Du : Fin d → E d → ℝ) (g : E d → ℝ) (Dg : Fin d → E d → ℝ) : ℝ :=
  ∫ x in U, (∑ i, Du i x * Dg i x) + q x * u x * g x

/-- A chosen weak solution of `(-Δ + q)u = 0` with boundary representative `f`, when one exists,
and the zero function otherwise. This total choice is used only to define the pairing; the wanted
solvability theorem below ensures that the non-default branch applies under its hypotheses. -/
noncomputable def chosenSchrodingerSolution {d : ℕ} (U : Set (E d)) (q f : E d → ℝ) :
    E d → ℝ :=
  open Classical in
  if h : ∃ u, IsSchrodingerWeakSolution U q u ∧ SameBoundaryTrace U u f then h.choose else 0

/-- A chosen weak gradient of `u` on `U`, when one exists, and the zero field otherwise. -/
noncomputable def chosenWeakGradient {d : ℕ} (U : Set (E d)) (u : E d → ℝ) :
    Fin d → E d → ℝ :=
  open Classical in
  if h : ∃ Du, IsWeakGradient U u Du then h.choose else 0

/-- **Weak Schrödinger Dirichlet-to-Neumann pairing.** Choose the weak solution `u_f` with boundary
representative `f`, a weak gradient of `u_f`, and a weak gradient of the second representative `g`,
defaulting each unavailable choice to zero, and evaluate
`∫_U (∇u_f · ∇g + q u_f g)`.

Under the hypotheses of the wanted theorems below, this is the standard weak realization of
`⟨Λ_q f, g⟩`, equivalent by Green's identity to Uhlmann's strong normal-derivative definition.

Source: G. Uhlmann, “Electrical impedance tomography and Calderón's problem”, *Inverse Problems* 25
(2009), 123011, read in the author's revised copy (2009), §5, equations (36)–(37). -/
noncomputable def schrodingerDtNMap {d : ℕ} (U : Set (E d)) (q f g : E d → ℝ) : ℝ :=
  let u := chosenSchrodingerSolution U q f
  let Du := chosenWeakGradient U u
  let Dg := chosenWeakGradient U g
  schrodingerForm U q u Du g Dg

/-- Bilinearity of a pairing on `H¹(U)` representatives. -/
def IsBilinearOnH1 {d : ℕ} (U : Set (E d))
    (B : (E d → ℝ) → (E d → ℝ) → ℝ) : Prop :=
  (∀ {f g h}, MemH1On U f → MemH1On U g → MemH1On U h →
      B (f + g) h = B f h + B g h) ∧
    (∀ (a : ℝ) {f g}, MemH1On U f → MemH1On U g → B (a • f) g = a * B f g) ∧
    (∀ {f g h}, MemH1On U f → MemH1On U g → MemH1On U h →
      B f (g + h) = B f g + B f h) ∧
    ∀ (a : ℝ) {f g}, MemH1On U f → MemH1On U g → B f (a • g) = a * B f g

/-- **Unique weak solvability of the Schrödinger Dirichlet problem.** On a nonempty connected
bounded Lipschitz domain in dimension at least two, a bounded real potential for which zero is not a
Dirichlet eigenvalue has, for every represented boundary trace, a weak solution unique almost
everywhere among solutions with that trace.

This module uses real-valued potentials because `IsWeakSolutionOn` is currently real-valued; the
source states the bounded-potential problem in the corresponding `L∞` setting. `_hd`, `_hconn`, and
`_hne` retain the page's standing domain assumptions even though the displayed conclusion does not
mention them.

Source: Uhlmann (2009), author's revised copy, §5, equations (36)–(37). -/
public theorem_wanted existsUnique_schrodingerWeakSolution
    (d : ℕ) (_hd : 2 ≤ d) (U : Set (E d)) (_hU : IsBoundedLipschitzDomain U)
    (_hne : U.Nonempty) (_hconn : IsConnected U) (q : E d → ℝ)
    (_hq : MemLp q ⊤ (volume.restrict U)) (_hzero : NoZeroDirichletEigenvalue U q)
    (f : E d → ℝ) (_hf : MemH1On U f) :
    ∃ u, IsSchrodingerWeakSolution U q u ∧ SameBoundaryTrace U u f ∧
      ∀ v, IsSchrodingerWeakSolution U q v → SameBoundaryTrace U v f →
        v =ᵐ[volume.restrict U] u

/-- The weak Schrödinger Dirichlet-to-Neumann pairing is bilinear on `H¹(U)` boundary
representatives. `_hd`, `_hconn`, and `_hne` retain the page's standing domain assumptions even
though the displayed conclusion does not mention them. -/
public theorem_wanted schrodingerDtNMap_bilinear
    (d : ℕ) (_hd : 2 ≤ d) (U : Set (E d)) (_hU : IsBoundedLipschitzDomain U)
    (_hne : U.Nonempty) (_hconn : IsConnected U) (q : E d → ℝ)
    (_hq : MemLp q ⊤ (volume.restrict U)) (_hzero : NoZeroDirichletEigenvalue U q) :
    IsBilinearOnH1 U (schrodingerDtNMap U q)

/-- The weak Schrödinger Dirichlet-to-Neumann pairing depends only on the two boundary traces, not
on their `H¹(U)` representatives. `_hd`, `_hconn`, and `_hne` retain the page's standing domain
assumptions even though the displayed conclusion does not mention them. -/
public theorem_wanted schrodingerDtNMap_congr
    (d : ℕ) (_hd : 2 ≤ d) (U : Set (E d)) (_hU : IsBoundedLipschitzDomain U)
    (_hne : U.Nonempty) (_hconn : IsConnected U) (q : E d → ℝ)
    (_hq : MemLp q ⊤ (volume.restrict U)) (_hzero : NoZeroDirichletEigenvalue U q)
    {f f' g g' : E d → ℝ} (_hf : MemH1On U f) (_hf' : MemH1On U f')
    (_hg : MemH1On U g) (_hg' : MemH1On U g')
    (_htracef : SameBoundaryTrace U f f') (_htraceg : SameBoundaryTrace U g g') :
    schrodingerDtNMap U q f g = schrodingerDtNMap U q f' g'

/-- The weak Schrödinger Dirichlet-to-Neumann pairing is bounded in the quotient trace norm, hence
represents a bounded map `H¹/²(∂U) → H⁻¹/²(∂U)`. `_hd`, `_hconn`, and `_hne` retain the page's
standing domain assumptions even though the displayed conclusion does not mention them. -/
public theorem_wanted schrodingerDtNMap_bounded
    (d : ℕ) (_hd : 2 ≤ d) (U : Set (E d)) (_hU : IsBoundedLipschitzDomain U)
    (_hne : U.Nonempty) (_hconn : IsConnected U) (q : E d → ℝ)
    (_hq : MemLp q ⊤ (volume.restrict U)) (_hzero : NoZeroDirichletEigenvalue U q) :
    ∃ C ≥ 0, ∀ f g, MemH1On U f → MemH1On U g →
      |schrodingerDtNMap U q f g| ≤ C * boundaryTraceNorm U f * boundaryTraceNorm U g

/-- For a real bounded potential, the weak Schrödinger Dirichlet-to-Neumann pairing is symmetric.
`_hd`, `_hconn`, and `_hne` retain the page's standing domain assumptions even though the displayed
conclusion does not mention them. -/
public theorem_wanted schrodingerDtNMap_symmetric
    (d : ℕ) (_hd : 2 ≤ d) (U : Set (E d)) (_hU : IsBoundedLipschitzDomain U)
    (_hne : U.Nonempty) (_hconn : IsConnected U) (q : E d → ℝ)
    (_hq : MemLp q ⊤ (volume.restrict U)) (_hzero : NoZeroDirichletEigenvalue U q)
    {f g : E d → ℝ} (_hf : MemH1On U f) (_hg : MemH1On U g) :
    schrodingerDtNMap U q f g = schrodingerDtNMap U q g f

/-- **Alessandrini identity for Schrödinger Dirichlet-to-Neumann maps.** Let `d ≥ 2` and let
`U ⊆ ℝᵈ` be a nonempty, connected, bounded Lipschitz domain. Let `q₁, q₂ ∈ L∞(U)` be real
potentials such that zero is not a Dirichlet eigenvalue of either `-Δ + qⱼ`. For boundary data
`f₁, f₂ ∈ H¹/²(∂U)`, represented by `H¹(U)` functions, let `u₁, u₂ ∈ H¹(U)` be the corresponding
unique weak solutions of `(-Δ + q₁)u₁ = 0` and `(-Δ + q₂)u₂ = 0`. Then

`⟨(Λ_{q₁} - Λ_{q₂})f₁, f₂⟩ = ∫_U (q₁ - q₂) u₁ u₂`.

The pairing is the plain choice-based definition `schrodingerDtNMap`; its independence from boundary
representatives, boundedness, bilinearity, and symmetry are separate wanted theorems above. The
weak energy pairing is equivalent to the strong normal-derivative map by Green's identity.

This is the real-valued specialization supported by the repository's weak-equation infrastructure.
`_hd`, `_hconn`, and `_hne` retain the page's standing domain assumptions even though the displayed
identity does not mention them.

Source: Uhlmann (2009), author's revised copy, §6.1, equation (38), together with the
Dirichlet-to-Neumann graph in §5, equations (36)–(37). -/
public theorem_wanted alessandriniIdentity
    (d : ℕ) (_hd : 2 ≤ d) (U : Set (E d)) (_hU : IsBoundedLipschitzDomain U)
    (_hne : U.Nonempty) (_hconn : IsConnected U) (q₁ q₂ : E d → ℝ)
    (_hq₁ : MemLp q₁ ⊤ (volume.restrict U)) (_hq₂ : MemLp q₂ ⊤ (volume.restrict U))
    (_hzero₁ : NoZeroDirichletEigenvalue U q₁) (_hzero₂ : NoZeroDirichletEigenvalue U q₂)
    (f₁ f₂ u₁ u₂ : E d → ℝ) (_hf₁ : MemH1On U f₁) (_hf₂ : MemH1On U f₂)
    (_hu₁ : IsSchrodingerWeakSolution U q₁ u₁)
    (_hu₂ : IsSchrodingerWeakSolution U q₂ u₂)
    (_htrace₁ : SameBoundaryTrace U u₁ f₁) (_htrace₂ : SameBoundaryTrace U u₂ f₂) :
    schrodingerDtNMap U q₁ f₁ f₂ - schrodingerDtNMap U q₂ f₁ f₂ =
      ∫ x in U, (q₁ x - q₂ x) * u₁ x * u₂ x

end MathlibExt.Analysis.PDE.SchrodingerDtNAlessandrini
