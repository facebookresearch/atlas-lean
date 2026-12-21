/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# Poisson manifolds and Hamiltonian vector fields

A Poisson structure on a finite-dimensional smooth manifold `M` is a bracket on the smooth
real functions `C^∞(M)` that makes them a Lie algebra and is a derivation in each argument.
`PoissonStructure` records it, `PoissonStructure.IsHamiltonianVectorField` says that a vector field
`X` satisfies `X[G] = {G, H}` for every smooth `G`, and `PoissonStructure.IsCasimir` defines
Casimir functions. The wanted statements are the existence and uniqueness of Hamiltonian vector
fields, the equations of motion along their integral curves, the bracket identity
`[X_H, X_K] = -X_{H, K}`, the characterization of Casimir functions,
the Poisson tensor, the Schouten-bracket form of the Jacobi identity, and the symplectic structure
of a nondegenerate Poisson manifold.

## Implementation notes

* Vector fields are sections `(x : M) → TangentSpace I x`; `X[G]` at `x` is `dG(x)(X x)`, with
  `dG(x)` the manifold derivative of `G`.
* Bivector and trivector fields are families of multilinear forms on the cotangent spaces
  `T*ₓM = TₓM →L[ℝ] ℝ`. The Schouten bracket and the closedness of a 2-form are wanted
  definitions, since Mathlib has neither.
* The manifold is Hausdorff, as manifolds usually are.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Physics.PoissonManifoldWanted

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A **Poisson structure** (Poisson bracket) on the manifold `M`: an `ℝ`-bilinear bracket
`{·, ·}` on the smooth functions `C^∞(M)` that is skew-symmetric, satisfies the Jacobi identity
`{f, {g, h}} + {g, {h, f}} + {h, {f, g}} = 0`, and is a derivation,
`{f g, h} = f {g, h} + {f, h} g`. The manifold with this bracket is a Poisson manifold.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.1, Definition 10.1.1, p. 328; A. Weinstein, "The local structure of
Poisson manifolds", Journal of Differential Geometry 18 (1983), 523–557, Section 1, p. 527. -/
structure PoissonStructure where
  bracket : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯
  skew : ∀ f g, bracket f g = -bracket g f
  jacobi : ∀ f g h,
    bracket f (bracket g h) + bracket g (bracket h f) + bracket h (bracket f g) = 0
  leibniz : ∀ f g h, bracket (f * g) h = f * bracket g h + bracket f h * g

variable {I M}

/-- The differential `dF(x)` of a smooth function `F` at `x`, a covector at `x`.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.4, p. 340. -/
noncomputable def differential (F : C^∞⟮I, M; ℝ⟯) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  mfderiv I 𝓘(ℝ, ℝ) ⇑F x

/-- A vector field `X` is smooth: it is a smooth section of the tangent bundle.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.2, p. 333. -/
def IsSmoothVectorField (X : (x : M) → TangentSpace I x) : Prop :=
  ContMDiff I I.tangent ∞ (fun x ↦ (X x : TangentBundle I M))

namespace PoissonStructure

variable (P : PoissonStructure I M)

/-- `X` is a Hamiltonian vector field of `h`: `X[g] = {g, h}` for every smooth `g`, that is
`dg(x)(X x) = {g, h}(x)` at every point `x`.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.2, Proposition 10.2.1, Eq. (10.2.1), p. 333. -/
def IsHamiltonianVectorField (h : C^∞⟮I, M; ℝ⟯) (X : (x : M) → TangentSpace I x) : Prop :=
  ∀ (g : C^∞⟮I, M; ℝ⟯) (x : M), differential g x (X x) = P.bracket g h x

/-- `C` is a Casimir function: `{C, f} = 0` for every smooth `f`.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.2, p. 335; A. Weinstein, "The local structure of Poisson manifolds",
Journal of Differential Geometry 18 (1983), 523–557, Section 1, p. 529. -/
def IsCasimir (C : C^∞⟮I, M; ℝ⟯) : Prop :=
  ∀ f : C^∞⟮I, M; ℝ⟯, P.bracket C f = 0

end PoissonStructure

/-- The Schouten bracket `[A, B]` of two bivector fields, a trivector field.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.6, Theorem 10.6.1, pp. 353–355. -/
public def_wanted schoutenBracket
    (A B : (x : M) → (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ) :
    (x : M) → (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ]
      (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ

/-- A family `ω` of bilinear forms on the tangent spaces is a closed 2-form: it is smooth and its
exterior derivative vanishes.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.4, p. 344. -/
public def_wanted IsClosedTwoForm
    (ω : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ) : Prop

/-- **Hamiltonian vector fields.** For every smooth function `h` on a Poisson manifold there is a
smooth vector field `X_h` with `X_h[g] = {g, h}` for every smooth `g`, and any two vector fields
with this property are equal.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.2, Proposition 10.2.1, p. 333. -/
theorem_wanted exists_unique_hamiltonianVectorField (P : PoissonStructure I M)
    (h : C^∞⟮I, M; ℝ⟯) :
    (∃ X : (x : M) → TangentSpace I x, IsSmoothVectorField X ∧ P.IsHamiltonianVectorField h X) ∧
      ∀ X Y : (x : M) → TangentSpace I x, P.IsHamiltonianVectorField h X →
        P.IsHamiltonianVectorField h Y → X = Y

/-- **Equations of motion.** Along an integral curve `γ` of a Hamiltonian vector field of `H`,
every smooth function `F` satisfies `d/dt F(γ(t)) = {F, H}(γ(t))`.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.2, Proposition 10.2.3(i), p. 334. -/
theorem_wanted hasDerivAt_comp_of_isMIntegralCurve (P : PoissonStructure I M)
    (h : C^∞⟮I, M; ℝ⟯) (X : (x : M) → TangentSpace I x) (hX : P.IsHamiltonianVectorField h X)
    (γ : ℝ → M) (hγ : IsMIntegralCurve γ X) (F : C^∞⟮I, M; ℝ⟯) (t : ℝ) :
    HasDerivAt (fun s => F (γ s)) (P.bracket F h (γ t)) t

/-- **`h ↦ X_h` is a Lie algebra antihomomorphism:** `[X_f, X_g] = -X_{f, g}`, where `X_f`, `X_g`
and `X_{f, g}` are the Hamiltonian vector fields of `f`, `g` and `{f, g}`, and `[·, ·]` is the Lie
bracket of vector fields.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.2, Proposition 10.2.2, p. 333. -/
theorem_wanted mlieBracket_hamiltonianVectorField (P : PoissonStructure I M)
    (f g : C^∞⟮I, M; ℝ⟯) (Xf Xg Xfg : (x : M) → TangentSpace I x)
    (hf : P.IsHamiltonianVectorField f Xf) (hg : P.IsHamiltonianVectorField g Xg)
    (hfg : P.IsHamiltonianVectorField (P.bracket f g) Xfg) :
    VectorField.mlieBracket I Xf Xg = -Xfg

/-- **Casimir functions.** A smooth function `C` is a Casimir function exactly when its
Hamiltonian vector field is zero.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.2, p. 335; A. Weinstein, "The local structure of Poisson manifolds",
Journal of Differential Geometry 18 (1983), 523–557, Section 1, p. 529. -/
theorem_wanted isCasimir_iff_isHamiltonianVectorField_zero (P : PoissonStructure I M)
    (C : C^∞⟮I, M; ℝ⟯) :
    P.IsCasimir C ↔ P.IsHamiltonianVectorField C 0

/-- **The Poisson tensor.** There is an antisymmetric bilinear form `B(x)` on each cotangent space
with `B(x)(dF(x), dG(x)) = {F, G}(x)` for all smooth `F`, `G` and every point `x`, and any two
families of bilinear forms with this property are equal.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.4, pp. 340–341. -/
theorem_wanted exists_unique_poissonTensor (P : PoissonStructure I M) :
    (∃ B : (x : M) → (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ,
      (∀ x α β, B x α β = -B x β α) ∧
        ∀ (F G : C^∞⟮I, M; ℝ⟯) (x : M),
          B x (differential F x) (differential G x) = P.bracket F G x) ∧
      ∀ B B' : (x : M) → (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ,
        (∀ (F G : C^∞⟮I, M; ℝ⟯) (x : M),
          B x (differential F x) (differential G x) = P.bracket F G x) →
        (∀ (F G : C^∞⟮I, M; ℝ⟯) (x : M),
          B' x (differential F x) (differential G x) = P.bracket F G x) → B = B'

/-- **The Jacobi identity is the vanishing of the Schouten bracket.** For a skew-symmetric bilinear
bracket on `C^∞(M)` that is a derivation, with tensor `B`, `B(x)(dF(x), dG(x)) = {F, G}(x)`, the
Jacobi identity holds exactly when the Schouten bracket `[B, B]` vanishes.

Source: A. Weinstein, "The local structure of Poisson manifolds", Journal of Differential
Geometry 18 (1983), 523–557, Section 1, p. 527; J. E. Marsden and T. S. Ratiu, *Introduction to
Mechanics and Symmetry*, 2nd ed., Springer, 1999, Section 10.6, Theorem 10.6.2, pp. 357–358. -/
theorem_wanted jacobi_iff_schoutenBracket_eq_zero
    (br : C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯ →ₗ[ℝ] C^∞⟮I, M; ℝ⟯)
    (hskew : ∀ f g, br f g = -br g f)
    (hleibniz : ∀ f g h, br (f * g) h = f * br g h + br f h * g)
    (B : (x : M) → (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ (F G : C^∞⟮I, M; ℝ⟯) (x : M),
      B x (differential F x) (differential G x) = br F G x) :
    (∀ f g h, br f (br g h) + br g (br h f) + br h (br f g) = 0) ↔ ❰schoutenBracket❱ B B = 0

/-- **A nondegenerate Poisson manifold is symplectic.** If the Poisson tensor `B` is nondegenerate
at every point, then there is a closed nondegenerate 2-form `ω` with
`ω(X_F, X_G) = {F, G}` for the Hamiltonian vector fields `X_F`, `X_G` of all smooth `F`, `G`.

Source: J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed.,
Springer, 1999, Section 10.4, the Pauli–Jost theorem, p. 344. -/
theorem_wanted symplectic_of_nondegenerate (P : PoissonStructure I M)
    (B : (x : M) → (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] (TangentSpace I x →L[ℝ] ℝ) →ₗ[ℝ] ℝ)
    (hB : ∀ (F G : C^∞⟮I, M; ℝ⟯) (x : M),
      B x (differential F x) (differential G x) = P.bracket F G x)
    (hnd : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ), (∀ β, B x α β = 0) → α = 0) :
    ∃ ω : (x : M) → TangentSpace I x →ₗ[ℝ] TangentSpace I x →ₗ[ℝ] ℝ,
      (∀ x v w, ω x v w = -ω x w v) ∧ (∀ x v, (∀ w, ω x v w = 0) → v = 0) ∧
        ❰IsClosedTwoForm❱ ω ∧
        ∀ (F G : C^∞⟮I, M; ℝ⟯) (XF XG : (x : M) → TangentSpace I x),
          P.IsHamiltonianVectorField F XF → P.IsHamiltonianVectorField G XG →
            ∀ x, ω x (XF x) (XG x) = P.bracket F G x

end WantedExt.Physics.PoissonManifoldWanted

end
