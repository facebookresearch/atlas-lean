/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.LinearAlgebra.Alternating.DomCoprod
public import Mathlib.LinearAlgebra.Determinant

/-!
# Symplectic manifolds and symplectomorphisms

We use actual tangent forms, chartwise exterior differentiation, and the manifold derivative
for pullback. The definition does not require the manifold to be nonempty or its model dimension
to be even. The latter is a consequence of nondegeneracy at any chosen point.

## References

- [A. Cannas da Silva, *Lectures on Symplectic Geometry*
  (January 2006 revision, §§1.3–1.4, pp. 6–7; Homework 2, p. 13)][cannasDaSilva2006lectures].
-/

@[expose] public noncomputable section

namespace MathlibExt.Geometry.Symplectic

open Set
open scoped ContDiff Manifold

local notation "Coords " n => EuclideanSpace ℝ (Fin n)

/-- A real `k`-form field on an `n`-manifold, with no regularity condition imposed yet.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.3, p. 6; Homework 2, p. 13)][cannasDaSilva2006lectures]. -/
abbrev Form (n k : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coords n) M] :=
  (p : M) → TangentSpace (𝓡 n) p [⋀^Fin k]→L[ℝ] ℝ

variable {n m k : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Coords n) M] [ChartedSpace (Coords m) N]

/-- The pointwise pullback of a tangent form by the manifold derivative. For a smooth map this
is the usual pullback, with the derivative inserted in every argument of the target form.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.4, p. 7, footnote 1)][cannasDaSilva2006lectures]. -/
def pullback (f : M → N) (α : Form m k N) : Form n k M := fun p =>
  (α (f p)).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 m) f p)

/-- The representative of a tangent form in a boundaryless chart, obtained by pulling it back
along the inverse chart. Only its values on the chart target are used.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.3, p. 6 and §1.4, p. 7, footnote 1)][cannasDaSilva2006lectures]. -/
def chartForm (α : Form n k M) (e : OpenPartialHomeomorph M (Coords n))
    (z : Coords n) : (Coords n) [⋀^Fin k]→L[ℝ] ℝ :=
  (α (e.symm z)).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 n) e.symm z)

/-- A form field is smooth when its representative in each chart of the given atlas is smooth
on the chart target.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.3, p. 6, smoothness of the two-form field)][cannasDaSilva2006lectures]. -/
def IsSmoothForm (α : Form n k M) : Prop :=
  ∀ e ∈ atlas (Coords n) M, ContDiffOn ℝ ∞ (chartForm α e) e.target

/-- The exterior derivative of a smooth form, evaluated in the chart at the given point and
transported back to the tangent space. The local derivative is Mathlib's `extDeriv`.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.3, p. 6, exterior derivative and closedness)][cannasDaSilva2006lectures]. -/
def exteriorDerivative (α : Form n k M) : Form n (k + 1) M := fun p =>
  let e := chartAt (Coords n) p
  (extDeriv (chartForm α e) (e p)).compContinuousLinearMap (mfderiv (𝓡 n) (𝓡 n) e p)

/-- A symplectic form on a boundaryless smooth real manifold is a smooth closed two-form
whose alternating bilinear form on each tangent space is nondegenerate. Equipping a manifold
with such data makes it symplectic. There is no dimension or nonemptiness hypothesis here.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.3, Definitions 1.5–1.6, p. 6)][cannasDaSilva2006lectures]. -/
structure SymplecticForm (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Coords n) M]
    [IsManifold (𝓡 n) ∞ M] where
  form : Form n 2 M
  smooth : IsSmoothForm form
  closed : ∀ p, exteriorDerivative form p = 0
  nondegenerate : ∀ p (v : TangentSpace (𝓡 n) p), v ≠ 0 →
    ∃ w : TangentSpace (𝓡 n) p, form p ![v, w] ≠ 0

variable [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 m) ∞ N]

/-- A symplectic map is a smooth map whose pullback of the target form is the source form.
The source states this condition only for diffeomorphisms (Definition 1.7).

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.4, Definition 1.7 and footnote 1, p. 7)][cannasDaSilva2006lectures]. -/
def IsSymplecticMap (σ : SymplecticForm n M) (η : SymplecticForm m N) (f : M → N) : Prop :=
  ContMDiff (𝓡 n) (𝓡 m) ∞ f ∧ pullback f η.form = σ.form

/-- A symplectic embedding is a smooth embedding that pulls the target form back to the source
form. The embedding property is Mathlib's smooth immersion with the subspace topology.
The source defines embeddings and pullback but not symplectic embeddings.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.4, p. 7, footnote 1; §3.1, Definition 3.1, p. 15)][cannasDaSilva2006lectures]. -/
def IsSymplecticEmbedding (σ : SymplecticForm n M) (η : SymplecticForm m N)
    (f : M → N) : Prop :=
  Manifold.IsSmoothEmbedding (𝓡 n) (𝓡 m) ∞ f ∧ pullback f η.form = σ.form

/-- A symplectomorphism is a diffeomorphism that pulls the target symplectic form back to the
source form.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.4, Definition 1.7, p. 7)][cannasDaSilva2006lectures]. -/
def IsSymplectomorphism (σ : SymplecticForm n M) (η : SymplecticForm m N)
    (f : M ≃ₘ⟮𝓡 n, 𝓡 m⟯ N) : Prop :=
  pullback (f : M → N) η.form = σ.form

/-- The `j`th exterior power of a scalar two-form is the iterated shuffle wedge product;
the empty wedge is `1`. This uses Mathlib's alternating product without any extra factorial.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(Homework 2, item 1(b), p. 13)][cannasDaSilva2006lectures]. -/
def wedgePower {V : Type*} [AddCommGroup V] [Module ℝ V] (α : V [⋀^Fin 2]→ₗ[ℝ] ℝ) :
    (j : ℕ) → V [⋀^Fin (2 * j)]→ₗ[ℝ] ℝ
  | 0 => AlternatingMap.constOfIsEmpty ℝ V (Fin 0) 1
  | j + 1 => (LinearMap.mul' ℝ ℝ).compAlternatingMap
      (((wedgePower α j).domCoprod α).domDomCongr
        (finSumFinEquiv.trans (finCongr (Nat.mul_succ 2 j).symm)))

/-- The normalized Liouville top form at a point is `σ^k / k!` in dimension `2*k`. It is
represented by its actual alternating map; smoothness and nonvanishing are stated separately.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(Homework 2, item 1(c), p. 13)][cannasDaSilva2006lectures]. -/
def liouvilleVolumeAt [ChartedSpace (Coords (2 * k)) M] [IsManifold (𝓡 (2 * k)) ∞ M]
    (σ : SymplecticForm (2 * k) M) (p : M) :
    TangentSpace (𝓡 (2 * k)) p [⋀^Fin (2 * k)]→ₗ[ℝ] ℝ :=
  ((k.factorial : ℝ)⁻¹) • wedgePower (σ.form p).toAlternatingMap k

/-- A top form determines an orientation when its positive charts cover the manifold and
changes between positive charts have positive Jacobian determinant. A chart is positive
when its pullback top form is positive on the standard ordered coordinate basis.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(Homework 2, item 1(c), p. 13, orientation from the volume form)][cannasDaSilva2006lectures]. -/
def IsOrientationFromTopForm (μ : Form n n M) : Prop :=
  let positive := fun e : OpenPartialHomeomorph M (Coords n) =>
    e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M ∧
      ∀ z ∈ e.target, 0 < chartForm μ e z (EuclideanSpace.basisFun (Fin n) ℝ)
  (∀ p : M, ∃ e, positive e ∧ p ∈ e.source) ∧
    ∀ e e', positive e → positive e' → ∀ z ∈ (e.symm.trans e').source,
      0 < LinearMap.det (fderiv ℝ (e.symm.trans e') z).toLinearMap

/-- If a symplectic manifold has a point, its fixed model dimension is even. Since the tangent
space at that point is the model vector space, this states its even dimension as well. The point
is needed to infer a model dimension from the pointwise hypothesis.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.3, p. 6, equality of tangent and manifold dimensions)][cannasDaSilva2006lectures]. -/
public theorem_wanted even_model_dimension (σ : SymplecticForm n M) (p : M) : Even n

/-- The normalized exterior power of a symplectic form is realized by a smooth nowhere-zero
top form and induces the orientation of the manifold. The smooth form has the specified
alternating map at every point, so the statement does not allow an arbitrary volume form.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(Homework 2, item 1(b)–(c), p. 13)][cannasDaSilva2006lectures]. -/
public theorem_wanted liouvilleVolume_spec [ChartedSpace (Coords (2 * k)) M]
    [IsManifold (𝓡 (2 * k)) ∞ M] (σ : SymplecticForm (2 * k) M) :
    ∃ μ : Form (2 * k) (2 * k) M,
      IsSmoothForm μ ∧ (∀ p, μ p ≠ 0 ∧ (μ p).toAlternatingMap = liouvilleVolumeAt σ p) ∧
      IsOrientationFromTopForm μ

/-- A symplectomorphism preserves the normalized Liouville volume: the pullback is taken
by inserting the manifold derivative in every argument of the top form.
The source does not prove that symplectomorphisms preserve the Liouville volume.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.4, Definition 1.7 and footnote 1, p. 7;
Homework 2, item 1(c), p. 13)][cannasDaSilva2006lectures]. -/
public theorem_wanted preserves_liouvilleVolume [ChartedSpace (Coords (2 * k)) M]
    [ChartedSpace (Coords (2 * k)) N] [IsManifold (𝓡 (2 * k)) ∞ M]
    [IsManifold (𝓡 (2 * k)) ∞ N] (σ : SymplecticForm (2 * k) M) (η : SymplecticForm (2 * k) N)
    (f : M ≃ₘ⟮𝓡 (2 * k), 𝓡 (2 * k)⟯ N) (hf : IsSymplectomorphism σ η f) :
    ∀ p : M, (liouvilleVolumeAt η (f p)).compLinearMap
      (mfderiv (𝓡 (2 * k)) (𝓡 (2 * k)) (f : M → N) p).toLinearMap = liouvilleVolumeAt σ p

/-- The symplectomorphisms of a fixed symplectic manifold form a subgroup of the permutations
of its underlying points, under composition. Membership requires a smooth diffeomorphism
and preservation of the given symplectic form.

Source: [A. Cannas da Silva, *Lectures on Symplectic Geometry*
(§1.4, Definition 1.7, p. 7; §9.3, p. 53)][cannasDaSilva2006lectures]. -/
public theorem_wanted exists_symplectomorphismSubgroup (σ : SymplecticForm n M) :
    ∃ G : Subgroup (Equiv.Perm M), ∀ e : Equiv.Perm M,
      e ∈ G ↔ ∃ f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M, f.toEquiv = e ∧ IsSymplectomorphism σ σ f

end MathlibExt.Geometry.Symplectic
