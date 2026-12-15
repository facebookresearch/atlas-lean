/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Geometry.WeinsteinConjecture3DWanted

/-!
# Contact manifolds, contact structures and contactomorphisms

A contact structure on a manifold `M` of odd dimension `2n + 1` is a field `ξ` of hyperplanes in
the tangent spaces that is locally the kernel of a one-form `α` for which the `(2n + 1)`-form
`α ∧ (dα)^n` vanishes nowhere. A diffeomorphism between contact manifolds is a contactomorphism
when its differential maps one contact structure onto the other.

This file uses the one-forms, two-forms and exterior derivative of
`MathlibExt.Geometry.WeinsteinConjecture3DWanted`: a one-form is a smooth section of the
cotangent bundle, and `IsExteriorDerivative I α dα` pins down the two-form `dα` by the identity
`dα(X, Y) = X(α(Y)) − Y(α(X)) − α([X, Y])`. The form `α ∧ (dα)^n` is evaluated pointwise by
`contactVolume`. The file defines contact forms, contact structures, co-orientability, contact
manifolds, the standard contact form on `ℝ^{2n+1}` and contactomorphisms. It states the
pointwise form of the contact condition and its agreement with the condition of
`MathlibExt.Geometry.WeinsteinConjecture3DWanted` in dimension `3`; that contact forms with the
same kernels differ by a smooth nowhere-vanishing function, a positive one when they define the
same co-orientation; that the standard form is a contact form; and that a diffeomorphism maps
the kernel of one nowhere-vanishing one-form onto the kernel of another exactly when it pulls
the second back to a multiple of the first.

Where a statement needs the exterior derivative to be alternating at every point, it assumes
that `M` is Hausdorff, as the page does: every tangent vector is then the value of a smooth
vector field.

## References

* [H. Geiges, *Contact manifold – definition* (Sections 1 and 2)][geiges2013contact]
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace MathlibExt.Geometry.ContactManifoldWanted

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem
  (OneForm TwoForm IsExteriorDerivative IsContactForm3)

/-- The value at `v_0, …, v_{2n}` of the top-degree form `a ∧ b^n` built from a covector `a` and
a bilinear form `b`, up to a constant factor: the sum over all permutations `σ` of
`0, …, 2n` of `sign(σ) a(v_{σ 0}) b(v_{σ 1}, v_{σ 2}) ⋯ b(v_{σ (2n−1)}, v_{σ (2n)})`. For an
alternating `b` and the determinant convention for wedge products this is
`2^n (a ∧ b^n)(v_0, …, v_{2n})`; other conventions change it by a nonzero constant factor, so
whether `a ∧ b^n` vanishes does not depend on the convention.

Source: introduced here, for the `(2n + 1)`-form `α ∧ (dα)^n` of
[H. Geiges, *Contact manifold – definition* (Definition 1.1)][geiges2013contact]. -/
def contactVolume {V : Type*} (n : ℕ) (a : V → ℝ) (b : V → V → ℝ) (v : Fin (2 * n + 1) → V) :
    ℝ :=
  ∑ σ : Equiv.Perm (Fin (2 * n + 1)), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    (a (v (σ 0)) * ∏ i : Fin n,
      b (v (σ ⟨2 * i.1 + 1, by have := i.2; omega⟩)) (v (σ ⟨2 * i.1 + 2, by have := i.2; omega⟩)))

section Contact

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A one-form `α` on a manifold `M` of dimension `2n + 1`, with exterior derivative `dα`, is a
contact form on a set `U ⊆ M` when the `(2n + 1)`-form `α ∧ (dα)^n` is nonzero at every point of
`U`: at every `x ∈ U`, some tangent vectors `v_0, …, v_{2n}` at `x` have
`contactVolume n α_x dα_x v ≠ 0`.

Source: [H. Geiges, *Contact manifold – definition* (Definition 1.1)][geiges2013contact]. -/
def IsContactFormOn (n : ℕ) (U : Set M) (α : OneForm I (M := M)) (dα : TwoForm I (M := M)) :
    Prop :=
  Module.finrank ℝ E = 2 * n + 1 ∧ IsExteriorDerivative I α dα ∧
    ∀ x ∈ U, ∃ v : Fin (2 * n + 1) → TangentSpace I x,
      contactVolume n (fun u ↦ α x u) (fun u w ↦ dα x u w) v ≠ 0

/-- A contact form on a manifold `M` of dimension `2n + 1`: a one-form `α`, with exterior
derivative `dα`, such that `α ∧ (dα)^n` vanishes nowhere on `M`.

Source: [H. Geiges, *Contact manifold – definition*
(Definitions 1.1 and 1.3)][geiges2013contact]. -/
def IsContactForm (n : ℕ) (α : OneForm I (M := M)) (dα : TwoForm I (M := M)) : Prop :=
  IsContactFormOn I n univ α dα

/-- A contact structure on a manifold `M` of dimension `2n + 1`: a field `ξ` of subspaces
`ξ_x ⊆ T_xM` that is locally the kernel of a contact form. Every point has a neighbourhood `U`
and a one-form `α`, with exterior derivative `dα`, that is a contact form on `U` with
`ξ_x = ker α_x` for every `x ∈ U`. As `α` vanishes nowhere on `U`, `ξ` is then a smooth field of
hyperplanes. On a Hausdorff manifold a contact form defined only near a point extends to `M`,
unchanged on a smaller neighbourhood, after multiplication by a bump function, so taking `α`
defined on all of `M` loses nothing.

Source: [H. Geiges, *Contact manifold – definition*
(Section 1 and Definition 1.1)][geiges2013contact]. -/
def IsContactStructure (n : ℕ) (ξ : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ (α : OneForm I (M := M)) (dα : TwoForm I (M := M)),
    IsContactFormOn I n U α dα ∧ ∀ x ∈ U, ξ x = LinearMap.ker (α x).toLinearMap

/-- A contact structure `ξ` is co-orientable when it is the kernel of a contact form defined on
all of `M`: `ξ_x = ker α_x` for every `x ∈ M`.

Source: [H. Geiges, *Contact manifold – definition* (Section 1)][geiges2013contact]. -/
def IsCoorientable (n : ℕ) (ξ : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  ∃ (α : OneForm I (M := M)) (dα : TwoForm I (M := M)), IsContactForm I n α dα ∧
    ∀ x, ξ x = LinearMap.ker (α x).toLinearMap

/-- A contact manifold: a Hausdorff, second-countable manifold `M` without boundary, of odd
dimension `2n + 1` with `n ≥ 1`, together with a contact structure `ξ` on `M`.

Source: [H. Geiges, *Contact manifold – definition* (Definition 1.2)][geiges2013contact]. The
source works with differential manifolds of odd dimension; it does not state the Hausdorff,
second-countable and boundaryless conditions, or `n ≥ 1`, explicitly. -/
def IsContactManifold (n : ℕ) (ξ : (x : M) → Submodule ℝ (TangentSpace I x)) : Prop :=
  T2Space M ∧ SecondCountableTopology M ∧ BoundarylessManifold I M ∧ 1 ≤ n ∧
    Module.finrank ℝ E = 2 * n + 1 ∧ IsContactStructure I n ξ

/-- Two one-forms `α` and `β` with the same kernels define the same co-orientation when they are
positive on the same tangent vectors.

Source: introduced here, for the co-orientations of
[H. Geiges, *Contact manifold – definition* (Section 1)][geiges2013contact]. -/
def SameCoorientation (α β : OneForm I (M := M)) : Prop :=
  ∀ (x : M) (v : TangentSpace I x), 0 < α x v ↔ 0 < β x v

/-- **The contact condition pointwise.** On a Hausdorff manifold of dimension `2n + 1`, a
one-form `α` with exterior derivative `dα` is a contact form on `U` exactly when, at every
`x ∈ U`, the covector `α_x` is nonzero and `dα_x` is nondegenerate on the hyperplane `ker α_x`:
every nonzero `u ∈ ker α_x` has some `w ∈ ker α_x` with `dα_x(u, w) ≠ 0`.

Source: [H. Geiges, *Contact manifold – definition* (Definition 1.1)][geiges2013contact] for the
contact condition. The source does not state this equivalent form of it. -/
public theorem_wanted isContactFormOn_iff [T2Space M] (n : ℕ)
    (hE : Module.finrank ℝ E = 2 * n + 1) (U : Set M) (α : OneForm I (M := M))
    (dα : TwoForm I (M := M)) (hdα : IsExteriorDerivative I α dα) :
    IsContactFormOn I n U α dα ↔
      ∀ x ∈ U, α x ≠ 0 ∧ ∀ u : TangentSpace I x, α x u = 0 → u ≠ 0 →
        ∃ w : TangentSpace I x, α x w = 0 ∧ dα x u w ≠ 0

/-- **Contact forms in dimension three.** On a Hausdorff manifold of dimension `3`, a one-form `α`
with a two-form `dα` is a contact form exactly when the pair satisfies the contact condition
`IsContactForm3` of `MathlibExt.Geometry.WeinsteinConjecture3DWanted`: `dα` is the exterior
derivative of `α`, and at every point `α_x ≠ 0` and `dα_x(u, v) ≠ 0` for some `u, v ∈ ker α_x`.

Source: [H. Geiges, *Contact manifold – definition* (Definition 1.1)][geiges2013contact] for the
contact condition `α ∧ dα ≠ 0`. The source does not state this comparison. -/
public theorem_wanted isContactForm_one_iff_isContactForm3 [T2Space M]
    (hE : Module.finrank ℝ E = 3) (α : OneForm I (M := M)) (dα : TwoForm I (M := M)) :
    IsContactForm I 1 α dα ↔ IsContactForm3 I α dα

/-- **Contact forms with the same kernels.** On a Hausdorff manifold, let `α` be a contact form
and let `β` be a one-form with exterior derivative `dβ`. Then `β` is a contact form with
`ker β_x = ker α_x` at every `x` exactly when `β = f α` for a smooth function `f : M → ℝ` that
vanishes nowhere.

Source: [H. Geiges, *Contact manifold – definition*
(Section 1 and Definition 1.1)][geiges2013contact]: a defining one-form is determined by its
kernel up to such a function, and `(f α) ∧ d(f α)^n = f^{n+1} α ∧ (dα)^n`. -/
public theorem_wanted isContactForm_and_ker_eq_iff [T2Space M] (n : ℕ) (α : OneForm I (M := M))
    (dα : TwoForm I (M := M)) (hα : IsContactForm I n α dα) (β : OneForm I (M := M))
    (dβ : TwoForm I (M := M)) (hdβ : IsExteriorDerivative I β dβ) :
    (IsContactForm I n β dβ ∧
        ∀ x, LinearMap.ker (β x).toLinearMap = LinearMap.ker (α x).toLinearMap) ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ≠ 0) ∧ ∀ x, β x = f x • α x

/-- **Contact forms with the same co-orientation.** On a Hausdorff manifold, let `α` be a
contact form and let `β` be a one-form with exterior derivative `dβ`. Then `β` is a contact form
with `ker β_x = ker α_x` at every `x` that defines the same co-orientation as `α` exactly when
`β = f α` for a smooth positive function `f : M → ℝ`.

Source: [H. Geiges, *Contact manifold – definition* (Section 1)][geiges2013contact]: once the
co-orientation is fixed, a defining one-form is determined up to a positive function. -/
public theorem_wanted isContactForm_and_sameCoorientation_iff [T2Space M] (n : ℕ)
    (α : OneForm I (M := M)) (dα : TwoForm I (M := M)) (hα : IsContactForm I n α dα)
    (β : OneForm I (M := M)) (dβ : TwoForm I (M := M)) (hdβ : IsExteriorDerivative I β dβ) :
    (IsContactForm I n β dβ ∧
        (∀ x, LinearMap.ker (β x).toLinearMap = LinearMap.ker (α x).toLinearMap) ∧
        SameCoorientation I α β) ↔
      ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, 0 < f x) ∧ ∀ x, β x = f x • α x

end Contact

/-! ### The standard contact form on `ℝ^{2n+1}` -/

/-- The coordinate `z` of `ℝ^{2n+1}` with coordinates `(z, x_1, …, x_n, y_1, …, y_n)`: the
coordinate `0` of `Fin (2n + 1) → ℝ`.

Source: introduced here, for the coordinates of the standard contact form. -/
def zIndex (n : ℕ) : Fin (2 * n + 1) :=
  ⟨0, by omega⟩

/-- The coordinate `x_i` of `ℝ^{2n+1}`, for `i = 0, …, n − 1`: the coordinate `1 + i` of
`Fin (2n + 1) → ℝ`.

Source: introduced here, for the coordinates of the standard contact form. -/
def xIndex {n : ℕ} (i : Fin n) : Fin (2 * n + 1) :=
  ⟨1 + i.1, by have := i.2; omega⟩

/-- The coordinate `y_i` of `ℝ^{2n+1}`, for `i = 0, …, n − 1`: the coordinate `1 + n + i` of
`Fin (2n + 1) → ℝ`.

Source: introduced here, for the coordinates of the standard contact form. -/
def yIndex {n : ℕ} (i : Fin n) : Fin (2 * n + 1) :=
  ⟨1 + n + i.1, by have := i.2; omega⟩

/-- The standard contact form `α_std = dz − ∑_i y_i dx_i` on `ℝ^{2n+1}` at a point `p`: the
covector `v ↦ v_z − ∑_i p_{y_i} v_{x_i}`.

Source: introduced here, for the standard contact form of
[H. Geiges, *Contact manifold – definition* (Section 2.1)][geiges2013contact], which uses
`dz + ∑_j x_j dy_j` instead. -/
def standardContactCovector (n : ℕ) (p : Fin (2 * n + 1) → ℝ) :
    (Fin (2 * n + 1) → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (zIndex n) -
    ∑ i : Fin n, p (yIndex i) • ContinuousLinearMap.proj (xIndex i)

/-- The standard contact structure `ξ_std = ker α_std` on `ℝ^{2n+1}`, at a point `p`.

Source: introduced here, for the standard contact structure of
[H. Geiges, *Contact manifold – definition* (Section 2.1)][geiges2013contact], which uses the
kernel of `dz + ∑_j x_j dy_j` instead. -/
def standardContactStructure (n : ℕ) (p : Fin (2 * n + 1) → ℝ) :
    Submodule ℝ (Fin (2 * n + 1) → ℝ) :=
  LinearMap.ker (standardContactCovector n p).toLinearMap

/-- **The standard contact form.** On `ℝ^{2n+1}` with coordinates `(z, x_1, …, x_n, y_1, …, y_n)`,
the form `α_std = dz − ∑_i y_i dx_i` is a contact form: some smooth one-form takes the values
`standardContactCovector n p`, and it is a contact form with its exterior derivative. Its kernel
`ξ_std` is then a co-orientable contact structure.

Source: [H. Geiges, *Contact manifold – definition* (Section 2.1)][geiges2013contact] states this
for `dz + ∑_j x_j dy_j` in coordinates `(x_1, y_1, …, x_n, y_n, z)`. The source does not state it
for `α_std`, which is the pullback of that form by the linear isomorphism sending the point
`(z, x, y)` to the point whose coordinates `x'_j`, `y'_j` and `z'` are `-y_j`, `x_j` and `z`. -/
public theorem_wanted standardContactCovector_isContactForm (n : ℕ) :
    (∃ (α : OneForm 𝓘(ℝ, Fin (2 * n + 1) → ℝ) (M := Fin (2 * n + 1) → ℝ))
        (dα : TwoForm 𝓘(ℝ, Fin (2 * n + 1) → ℝ) (M := Fin (2 * n + 1) → ℝ)),
        (∀ p, α p = standardContactCovector n p) ∧
          IsContactForm 𝓘(ℝ, Fin (2 * n + 1) → ℝ) n α dα) ∧
      IsCoorientable 𝓘(ℝ, Fin (2 * n + 1) → ℝ) n (standardContactStructure n)

/-! ### Contactomorphisms -/

section Contactomorphism

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- A diffeomorphism `φ : M₁ → M₂` is a contactomorphism from `ξ₁` to `ξ₂` when its differential
maps `ξ₁` onto `ξ₂`: `dφ_x(ξ₁(x)) = ξ₂(φ(x))` for every `x ∈ M₁`.

Source: [H. Geiges, *Contact manifold – definition* (Definition 2.2)][geiges2013contact]. -/
def IsContactomorphism (ξ₁ : (x : M₁) → Submodule ℝ (TangentSpace I₁ x))
    (ξ₂ : (y : M₂) → Submodule ℝ (TangentSpace I₂ y)) (φ : Diffeomorph I₁ I₂ M₁ M₂ ∞) : Prop :=
  ∀ x : M₁, (ξ₁ x).map (mfderiv I₁ I₂ φ x).toLinearMap = ξ₂ (φ x)

/-- A diffeomorphism `φ : M₁ → M₂` preserves the co-orientations given by one-forms `α₁` on `M₁`
and `α₂` on `M₂` when, for every tangent vector `v` at a point `x` of `M₁`, `α₂(dφ_x v)` is
positive exactly when `α₁(v)` is.

Source: introduced here, for the co-orientation-preserving contactomorphisms of
[H. Geiges, *Contact manifold – definition* (Section 2.1)][geiges2013contact]. -/
def PreservesCoorientation (α₁ : OneForm I₁ (M := M₁)) (α₂ : OneForm I₂ (M := M₂))
    (φ : Diffeomorph I₁ I₂ M₁ M₂ ∞) : Prop :=
  ∀ (x : M₁) (v : TangentSpace I₁ x), 0 < α₁ x v ↔ 0 < α₂ (φ x) (mfderiv I₁ I₂ φ x v)

/-- **Contactomorphisms and defining forms.** Let `α₁` and `α₂` be one-forms on `M₁` and `M₂`
that vanish nowhere, for instance contact forms. A diffeomorphism `φ : M₁ → M₂` maps the kernels
of `α₁` onto the kernels of `α₂` exactly when `φ^* α₂ = f α₁` for a smooth function
`f : M₁ → ℝ` that vanishes nowhere, that is, `α₂(dφ_x v) = f(x) α₁(v)` for all `x` and `v`.
When `φ^* α₂ = f α₁`, the map `φ` preserves the co-orientations given by `α₁` and `α₂` exactly
when `f` is positive.

Source: [H. Geiges, *Contact manifold – definition* (Definition 2.2)][geiges2013contact] for the
first part, for contact forms. The source does not state the second part. -/
public theorem_wanted isContactomorphism_iff (α₁ : OneForm I₁ (M := M₁))
    (α₂ : OneForm I₂ (M := M₂)) (h₁ : ∀ x, α₁ x ≠ 0) (h₂ : ∀ y, α₂ y ≠ 0)
    (φ : Diffeomorph I₁ I₂ M₁ M₂ ∞) :
    (IsContactomorphism I₁ I₂ (fun x ↦ LinearMap.ker (α₁ x).toLinearMap)
        (fun y ↦ LinearMap.ker (α₂ y).toLinearMap) φ ↔
      ∃ f : M₁ → ℝ, ContMDiff I₁ 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x, f x ≠ 0) ∧
        ∀ (x : M₁) (v : TangentSpace I₁ x), α₂ (φ x) (mfderiv I₁ I₂ φ x v) = f x * α₁ x v) ∧
    ∀ f : M₁ → ℝ,
      (∀ (x : M₁) (v : TangentSpace I₁ x), α₂ (φ x) (mfderiv I₁ I₂ φ x v) = f x * α₁ x v) →
        (PreservesCoorientation I₁ I₂ α₁ α₂ φ ↔ ∀ x, 0 < f x)

end Contactomorphism

end MathlibExt.Geometry.ContactManifoldWanted
