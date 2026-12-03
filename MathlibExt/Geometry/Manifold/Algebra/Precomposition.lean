/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Precomposition on algebras of differentiable functions

For a nontrivially normed field `𝕜`, normed model spaces with models with corners `I, J`,
charted topological spaces `M, N`, and a normed `𝕜`-algebra `A` with
`[ContMDiffRing 𝓘(𝕜, A) n A]`, a bundled `C^n` map `f : M → N` acts on `A`-valued
`C^n` functions by `g ↦ g.comp f`. This is a `𝕜`-algebra homomorphism, preserving
identity maps and contravariant composition. Evaluation sends it to `g (f x)`.
All carrier universes and the order `n : WithTop ℕ∞` remain independent.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Manifold

namespace ContMDiffMap

universe u𝕜 uE uF uH uH' uM uN uA

variable {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type uH} [TopologicalSpace H] {H' : Type uH'} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N]
  {A : Type uA} [NormedRing A] [NormedAlgebra 𝕜 A]
  {n : WithTop ℕ∞} [ContMDiffRing 𝓘(𝕜, A) n A]

/-- For charted topological spaces `M, N` with models with corners `I, J` on normed
spaces over a nontrivially normed field `𝕜`, and a normed `𝕜`-algebra `A` with
`[ContMDiffRing 𝓘(𝕜, A) n A]`, precomposition by `f : C^n⟮I, M; J, N⟯` is the algebra map
`C^n⟮J, N; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] C^n⟮I, M; 𝓘(𝕜, A), A⟯`, `g ↦ g.comp f`. It preserves `0`, `1`,
addition, multiplication and constant scalar functions. No `IsManifold` instance,
commutativity of `A` or identification of carrier universes is required. -/
def compRightAlgHom (f : C^n⟮I, M; J, N⟯) :
    C^n⟮J, N; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] C^n⟮I, M; 𝓘(𝕜, A), A⟯ where
  toFun g := g.comp f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- For charted spaces `M, N` with normed models `I, J` over a nontrivially normed
field `𝕜`, a normed `𝕜`-algebra `A` with `[ContMDiffRing 𝓘(𝕜, A) n A]`,
`f : C^n⟮I, M; J, N⟯` and `g : C^n⟮J, N; 𝓘(𝕜, A), A⟯`, `compRightAlgHom f g = g.comp f`. -/
@[simp]
lemma compRightAlgHom_apply (f : C^n⟮I, M; J, N⟯)
    (g : C^n⟮J, N; 𝓘(𝕜, A), A⟯) :
    compRightAlgHom (A := A) f g = g.comp f := rfl

/-- For a charted space `M` with a normed model `I` over a nontrivially normed field
`𝕜`, a normed `𝕜`-algebra `A`, and `[ContMDiffRing 𝓘(𝕜, A) n A]`, precomposition
by `ContMDiffMap.id : C^n⟮I, M; I, M⟯` is `AlgHom.id 𝕜 C^n⟮I, M; 𝓘(𝕜, A), A⟯`. -/
@[simp]
lemma compRightAlgHom_id :
    compRightAlgHom (A := A) (ContMDiffMap.id : C^n⟮I, M; I, M⟯) =
      AlgHom.id 𝕜 C^n⟮I, M; 𝓘(𝕜, A), A⟯ := by
  apply AlgHom.ext
  intro g
  apply ContMDiffMap.ext
  intro x
  rfl

/-- For charted spaces `M, N` with normed models `I, J` over a nontrivially normed
field `𝕜`, a normed `𝕜`-algebra `A` with `[ContMDiffRing 𝓘(𝕜, A) n A]`,
`f : C^n⟮I, M; J, N⟯`, `g : C^n⟮J, N; 𝓘(𝕜, A), A⟯` and `x : M`,
`compRightAlgHom f g x = g (f x)`. -/
@[simp]
lemma compRightAlgHom_eval (f : C^n⟮I, M; J, N⟯)
    (g : C^n⟮J, N; 𝓘(𝕜, A), A⟯) (x : M) :
    compRightAlgHom (A := A) f g x = g (f x) := rfl

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

/-- For charted spaces `M, N, P` with normed models `I, J, K` over a nontrivially
normed field `𝕜`, a normed `𝕜`-algebra `A` with
`[ContMDiffRing 𝓘(𝕜, A) n A]`, `f : C^n⟮I, M; J, N⟯` and `g : C^n⟮J, N; K, P⟯`,
`compRightAlgHom (g.comp f) = (compRightAlgHom f).comp (compRightAlgHom g)`.
The model, chart, carrier and algebra universes are independent. -/
@[simp]
lemma compRightAlgHom_comp (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; K, P⟯) :
    compRightAlgHom (A := A) (g.comp f) =
      (compRightAlgHom (A := A) f).comp (compRightAlgHom (A := A) g) := by
  apply AlgHom.ext
  intro h
  apply ContMDiffMap.ext
  intro x
  rfl

end ContMDiffMap
