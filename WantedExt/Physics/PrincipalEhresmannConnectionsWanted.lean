/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Manifold.GroupLieAlgebra
public import Mathlib.Geometry.Manifold.Submersion
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Algebra.Torsor.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace WantedExt.Physics.PrincipalEhresmann

open scoped Manifold ContDiff

/-- A finite-dimensional, Hausdorff, second countable smooth manifold without boundary. -/
structure SmoothManifold where
  Model : Type
  [modelNorm : NormedAddCommGroup Model]
  [modelSpace : NormedSpace ℝ Model]
  [finiteDimensional : FiniteDimensional ℝ Model]
  Carrier : Type
  [topology : TopologicalSpace Carrier]
  [charts : ChartedSpace Model Carrier]
  [smooth : IsManifold 𝓘(ℝ, Model) ∞ Carrier]
  [hausdorff : T2Space Carrier]
  [secondCountable : SecondCountableTopology Carrier]

attribute [instance] SmoothManifold.modelNorm SmoothManifold.modelSpace
  SmoothManifold.finiteDimensional SmoothManifold.topology SmoothManifold.charts
  SmoothManifold.smooth SmoothManifold.hausdorff SmoothManifold.secondCountable

/-- Smooth principal bundles, with equivariant trivializations on an open cover. -/
structure PrincipalBundle where
  base : SmoothManifold
  total : SmoothManifold
  group : SmoothManifold
  [groupStructure : Group group.Carrier]
  [lieGroup : LieGroup 𝓘(ℝ, group.Model) ∞ group.Carrier]
  projection : ContMDiffMap 𝓘(ℝ, total.Model) 𝓘(ℝ, base.Model) total.Carrier base.Carrier ∞
  submersion : Manifold.IsSubmersion 𝓘(ℝ, total.Model) 𝓘(ℝ, base.Model) ∞ projection
  surjective : Function.Surjective projection
  rightAction : total.Carrier → group.Carrier → total.Carrier
  action_smooth : ContMDiff (𝓘(ℝ, total.Model).prod 𝓘(ℝ, group.Model))
    𝓘(ℝ, total.Model) ∞ (fun z : total.Carrier × group.Carrier => rightAction z.1 z.2)
  action_one : ∀ p, rightAction p 1 = p
  action_mul : ∀ p g h, rightAction (rightAction p g) h = rightAction p (g * h)
  preserves_fibers : ∀ p g, projection (rightAction p g) = projection p
  free : ∀ p g, rightAction p g = p → g = 1
  transitive : ∀ p q, projection p = projection q → ∃ g, rightAction p g = q
  locally_trivial : ∀ x : base.Carrier, ∃ U : Set base.Carrier,
    IsOpen U ∧ x ∈ U ∧ ∃ ψ : OpenPartialHomeomorph total.Carrier
      (base.Carrier × group.Carrier),
      ψ.source = projection ⁻¹' U ∧ ψ.target = U ×ˢ Set.univ ∧
      ContMDiffOn 𝓘(ℝ, total.Model) (𝓘(ℝ, base.Model).prod 𝓘(ℝ, group.Model))
        ∞ ψ ψ.source ∧
      ContMDiffOn (𝓘(ℝ, base.Model).prod 𝓘(ℝ, group.Model)) 𝓘(ℝ, total.Model)
        ∞ ψ.symm ψ.target ∧
      (∀ p ∈ ψ.source, (ψ p).1 = projection p) ∧
      ∀ p ∈ ψ.source, ∀ g, ψ (rightAction p g) = ((ψ p).1, (ψ p).2 * g)

attribute [instance] PrincipalBundle.groupStructure PrincipalBundle.lieGroup

/-- The Lie algebra is the tangent space of the structure group at the identity. -/
abbrev LieAlgebra (B : PrincipalBundle) := GroupLieAlgebra 𝓘(ℝ, B.group.Model) B.group.Carrier

/-- A model norm on the fixed tangent space at the identity. -/
@[instance_reducible] def lieNorm (B : PrincipalBundle) : NormedAddCommGroup (LieAlgebra B) :=
  inferInstanceAs (NormedAddCommGroup B.group.Model)

attribute [local instance] lieNorm

/-- The model norm is compatible with the Lie algebra's real vector space structure. -/
@[instance_reducible] def lieNormedSpace (B : PrincipalBundle) : NormedSpace ℝ (LieAlgebra B) :=
  inferInstanceAs (NormedSpace ℝ B.group.Model)

attribute [local instance] lieNorm lieNormedSpace

/-- Smooth Lie-algebra-valued one-forms on the total space. -/
abbrev OneForm (B : PrincipalBundle) :=
  Cₛ^∞⟮𝓘(ℝ, B.total.Model); B.total.Model →L[ℝ] LieAlgebra B,
    fun p : B.total.Carrier => TangentSpace 𝓘(ℝ, B.total.Model) p →L[ℝ] LieAlgebra B⟯

/-- The infinitesimal action is the differential of the orbit map at the identity. -/
def fundamental (B : PrincipalBundle) (p : B.total.Carrier) :
    LieAlgebra B →L[ℝ] TangentSpace 𝓘(ℝ, B.total.Model) p :=
  mfderiv 𝓘(ℝ, B.group.Model) 𝓘(ℝ, B.total.Model) (B.rightAction p) 1

/-- The adjoint map is the differential of conjugation at the identity. -/
def adjoint (B : PrincipalBundle) (g : B.group.Carrier) : LieAlgebra B →L[ℝ] LieAlgebra B :=
  mfderiv 𝓘(ℝ, B.group.Model) 𝓘(ℝ, B.group.Model) (fun h => g * h * g⁻¹) 1

/-- The vertical tangent space is the kernel of the projection differential. -/
abbrev vertical (B : PrincipalBundle) (p : B.total.Carrier) :=
  (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.base.Model) B.projection p).ker

/-- `form` is a principal connection form: it reproduces the generators of the infinitesimal action,
`form p (fundamental B p A) = A`, and is equivariant,
`form (p g) ((R_g)_* v) = Ad(g⁻¹) (form p v)`. -/
def IsConnection (B : PrincipalBundle) (form : OneForm B) : Prop :=
  (∀ p A, form p (fundamental B p A) = A) ∧
  ∀ p g v, form (B.rightAction p g)
    (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.total.Model) (fun q => B.rightAction q g) p v) =
      adjoint B g⁻¹ (form p v)

/-- Smooth sections of the endomorphism bundle of the total tangent bundle. -/
abbrev TangentEndomorphism (B : PrincipalBundle) :=
  Cₛ^∞⟮𝓘(ℝ, B.total.Model); B.total.Model →L[ℝ] B.total.Model,
    fun p : B.total.Carrier => TangentSpace 𝓘(ℝ, B.total.Model) p →L[ℝ]
      TangentSpace 𝓘(ℝ, B.total.Model) p⟯

/-- `H` is a principal connection given as a distribution: each `H p` is a complement of the
vertical space `vertical B p`, the right action carries `H p` onto `H (p g)`, and `H` is smooth,
expressed by a smooth projection with range `H p` and kernel `vertical B p`. -/
def IsHorizontal (B : PrincipalBundle)
    (H : ∀ p : B.total.Carrier, Submodule ℝ (TangentSpace 𝓘(ℝ, B.total.Model) p)) : Prop :=
  (∃ Q : TangentEndomorphism B, ∀ p,
    (Q p).range = H p ∧ (Q p).ker = vertical B p ∧ (Q p).comp (Q p) = Q p) ∧
  (∀ p, IsCompl (vertical B p) (H p)) ∧
  ∀ p g, (H p).map
    (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.total.Model) (fun q => B.rightAction q g) p).toLinearMap =
      H (B.rightAction p g)

/-- Tensorial one-forms: horizontal and adjoint equivariant. -/
def IsTensorial (B : PrincipalBundle) (form : OneForm B) : Prop :=
  (∀ p v, v ∈ vertical B p → form p v = 0) ∧
  ∀ p g v, form (B.rightAction p g)
    (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.total.Model) (fun q => B.rightAction q g) p v) =
      adjoint B g⁻¹ (form p v)

/-- Pullback of the base tangent bundle to the total space. -/
abbrev BaseTangent (B : PrincipalBundle) :=
  Bundle.Pullback (B.projection : B.total.Carrier → B.base.Carrier)
    (TangentSpace 𝓘(ℝ, B.base.Model) : B.base.Carrier → Type)

/-- The pullback tangent fibers retain their additive group structure. -/
instance baseTangentAddGroup (B : PrincipalBundle) (p : B.total.Carrier) :
    AddCommGroup (BaseTangent B p) :=
  inferInstanceAs (AddCommGroup (TangentSpace 𝓘(ℝ, B.base.Model) (B.projection p)))

/-- Smooth families of linear maps from base tangent vectors to the Lie algebra. -/
abbrev AdjointFormLift (B : PrincipalBundle) :=
  Cₛ^∞⟮𝓘(ℝ, B.total.Model); B.base.Model →L[ℝ] LieAlgebra B,
    fun p : B.total.Carrier => BaseTangent B p →L[ℝ] LieAlgebra B⟯

/-- Equivariant representatives of base one-forms with values in the associated adjoint bundle. -/
def IsAdjointForm (B : PrincipalBundle) (form : AdjointFormLift B) : Prop :=
  ∀ p g v, form (B.rightAction p g) v = adjoint B g⁻¹ (form p v)


/-- The fiber of `P ×_Ad 𝔤`: `(p, A)` is identified with `(p g, Ad(g⁻¹) A)`. -/
def AdjointFiber (B : PrincipalBundle) (x : B.base.Carrier) :=
  Quot (fun a b : {p : B.total.Carrier // B.projection p = x} × LieAlgebra B =>
    ∃ g : B.group.Carrier, b.1.val = B.rightAction a.1.val g ∧ b.2 = adjoint B g⁻¹ a.2)

/-- A smooth Lie-algebra-valued one-form on an open subset of the base. -/
abbrev LocalOneForm (B : PrincipalBundle) (U : TopologicalSpace.Opens B.base.Carrier) :=
  Cₛ^∞⟮𝓘(ℝ, B.base.Model); B.base.Model →L[ℝ] LieAlgebra B,
    fun x : U => TangentSpace 𝓘(ℝ, B.base.Model) x →L[ℝ] LieAlgebra B⟯

/-- The unit tangent vector to the real line at zero. -/
def unitTangent : TangentSpace 𝓘(ℝ) (0 : ℝ) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (0 : ℝ)).symm 1

/-- **Connection forms, horizontal distributions and the affine space of principal connections.**
The infinitesimal right action identifies the Lie algebra `T₁G` with the vertical tangent bundle and
is the derivative of `p exp(t A)`. Smooth connection forms reproduce these generators and transform
by `Ad(g⁻¹)`; their kernels are exactly the smooth, invariant horizontal complements. A local
section pulls a connection back to its gauge potential. Connections form a nonempty real affine
space under tensorial one-forms, linearly identified with `Ω¹(M; ad P)`, where `ad P` has fibers
`AdjointFiber`. These base forms are encoded by their smooth equivariant representatives
`IsAdjointForm` on the pullback of the base tangent bundle. Each fundamental vector field is smooth,
and `Ad` is a linear action of the group on the Lie algebra.

Manifolds here are Hausdorff, second countable and without boundary. The norm on the fixed
Lie algebra is an auxiliary model norm.

Source: M. J. D. Hamilton, *Mathematical Gauge Theory*, Springer, 2017,
doi:10.1007/978-3-319-68439-0, Chapter 4, §4.2 and Chapter 5, §§5.1–5.2, Theorem 5.2.2.

Source: S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, 1963, Chapter
II, §1, Proposition 1.1.

Source: D. Bleecker, *Gauge Theory and Variational Principles*, 1981 (Dover reprint 2005), Chapters
1–2. -/
public theorem_wanted principal_ehresmann_connections (B : PrincipalBundle) :
  (∃ exp : LieAlgebra B → B.group.Carrier,
    ContMDiff 𝓘(ℝ, LieAlgebra B) 𝓘(ℝ, B.group.Model) ∞ exp ∧ exp 0 = 1 ∧
    (∀ (A : LieAlgebra B) (s t : ℝ), exp ((s + t) • A) = exp (s • A) * exp (t • A)) ∧
    (∀ A, mfderiv 𝓘(ℝ) 𝓘(ℝ, B.group.Model) (fun t : ℝ => exp (t • A)) 0 unitTangent = A) ∧
    ∀ p A, mfderiv 𝓘(ℝ) 𝓘(ℝ, B.total.Model)
      (fun t : ℝ => B.rightAction p (exp (t • A))) 0 unitTangent = fundamental B p A) ∧
  (∀ p, ∃ e : LieAlgebra B ≃L[ℝ] vertical B p,
    ∀ A, (e A).val = fundamental B p A) ∧
  (∀ A, ContMDiff 𝓘(ℝ, B.total.Model) (𝓘(ℝ, B.total.Model).tangent) ∞
    (fun p : B.total.Carrier =>
      (⟨p, fundamental B p A⟩ : TangentBundle 𝓘(ℝ, B.total.Model) B.total.Carrier))) ∧
  (∀ g, ∃ e : LieAlgebra B ≃L[ℝ] LieAlgebra B, ∀ A, e A = adjoint B g A) ∧
  (∀ A, adjoint B 1 A = A) ∧
  (∀ g h A, adjoint B (g * h) A = adjoint B g (adjoint B h A)) ∧
  (∀ form : OneForm B, IsConnection B form → IsHorizontal B (fun p => (form p).ker)) ∧
  (∀ H : ∀ p : B.total.Carrier, Submodule ℝ (TangentSpace 𝓘(ℝ, B.total.Model) p),
    IsHorizontal B H ↔ ∃! form : OneForm B, IsConnection B form ∧ ∀ p, (form p).ker = H p) ∧
  (∀ (form : OneForm B), IsConnection B form →
    ∀ (U : TopologicalSpace.Opens B.base.Carrier)
      (s : ContMDiffMap 𝓘(ℝ, B.base.Model) 𝓘(ℝ, B.total.Model) U B.total.Carrier ∞),
      (∀ x : U, B.projection (s x) = x.val) →
      ∃ A : LocalOneForm B U, ∀ x v,
        A x v = form (s x) (mfderiv 𝓘(ℝ, B.base.Model) 𝓘(ℝ, B.total.Model) s x v)) ∧
  (∃ form : OneForm B, IsConnection B form) ∧
  ∃ V : Submodule ℝ (OneForm B),
    (∀ form : OneForm B, form ∈ V ↔ IsTensorial B form) ∧
    (∃ affine : AddTorsor V {form : OneForm B // IsConnection B form},
      ∀ (a : V) (form : {form : OneForm B // IsConnection B form}),
        (affine.vadd a form).val = a.val + form.val) ∧
    ∃ W : Submodule ℝ (AdjointFormLift B),
      (∀ form : AdjointFormLift B, form ∈ W ↔ IsAdjointForm B form) ∧
      (∀ form : W, ∃! descended : ∀ x : B.base.Carrier,
          TangentSpace 𝓘(ℝ, B.base.Model) x → AdjointFiber B x,
        ∀ p v, descended (B.projection p) v =
          (Quot.mk _ (⟨p, rfl⟩, form.val p v) : AdjointFiber B (B.projection p))) ∧
      ∃ pullback : W ≃ₗ[ℝ] V, ∀ (form : W) p v,
        (pullback form).val p v = form.val p
          (mfderiv 𝓘(ℝ, B.total.Model) 𝓘(ℝ, B.base.Model) B.projection p v)

end WantedExt.Physics.PrincipalEhresmann
