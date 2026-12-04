/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions

/-!
# Precomposition on rings and algebras of differentiable functions

For charted topological spaces `M, N` with normed models with corners `I, J` over a
nontrivially normed field `𝕜`, a bundled `C^n` map `f : M → N` induces a ring homomorphism
on `C^n` functions into any topological semiring with a charted space and
`ContMDiffRing` structure. It sends `g` to `g.comp f`, with no normed, commutative or
manifold assumption on the semiring. For a normed `𝕜`-algebra, the same ring map is an
algebra map. Both retain identity, evaluation at `f x` and contravariant composition.
-/

@[expose] public section

noncomputable section

open scoped ContDiff Manifold

namespace ContMDiffMap

universe u𝕜 uE uF uG uH uH' uH'' uM uN uP uR uA uL

variable {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type uG} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type uH} [TopologicalSpace H] {H' : Type uH'} [TopologicalSpace H']
  {H'' : Type uH''} [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {K : ModelWithCorners 𝕜 G H''}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type uP} [TopologicalSpace P] [ChartedSpace H'' P]
  {n : WithTop ℕ∞}

section Ring

variable (R : Type uR) [Semiring R] [TopologicalSpace R]
  {ER : Type*} [NormedAddCommGroup ER] [NormedSpace 𝕜 ER]
  {HR : Type uL} [TopologicalSpace HR] [ChartedSpace HR R]
  {L : ModelWithCorners 𝕜 ER HR} [ContMDiffRing L n R]

/-- For charted topological spaces `M, N` with models `I, J` on normed spaces over a
nontrivially normed field `𝕜`, any charted topological semiring `R` with a normed model
`L` and `[ContMDiffRing L n R]`, and `f : C^n⟮I, M; J, N⟯`, precomposition is the
ring homomorphism `C^n⟮J, N; L, R⟯ →+* C^n⟮I, M; L, R⟯`, `g ↦ g.comp f`.
It preserves `0`, `1`, addition and multiplication; `R` need not be normed or commutative. -/
def compRightRingHom (f : C^n⟮I, M; J, N⟯) :
    C^n⟮J, N; L, R⟯ →+* C^n⟮I, M; L, R⟯ where
  toFun g := g.comp f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Under the charted-space, normed-model and `ContMDiffRing L n R` hypotheses of
`compRightRingHom`, `compRightRingHom R f g = g.comp f` for every `C^n` map `f` and
`R`-valued `C^n` function `g`. -/
@[simp]
lemma compRightRingHom_apply (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; L, R⟯) :
    compRightRingHom R f g = g.comp f := rfl

/-- For a charted topological space `M` over a normed model `I` over a nontrivially
normed field, and a charted topological semiring `R` with model `L` and
`[ContMDiffRing L n R]`, `compRightRingHom R (id : C^n⟮I, M; I, M⟯)` is the identity
ring homomorphism of `C^n⟮I, M; L, R⟯`. -/
@[simp]
lemma compRightRingHom_id :
    compRightRingHom R (ContMDiffMap.id : C^n⟮I, M; I, M⟯) =
      RingHom.id C^n⟮I, M; L, R⟯ := by
  ext g x
  rfl

/-- Under the charted-space, normed-model and `ContMDiffRing L n R` hypotheses of
`compRightRingHom`, evaluation satisfies `compRightRingHom R f g x = g (f x)`. -/
@[simp]
lemma compRightRingHom_eval (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; L, R⟯) (x : M) :
    compRightRingHom R f g x = g (f x) := rfl

/-- For charted spaces `M, N, P` with normed models `I, J, K` over a nontrivially
normed field, a charted topological semiring `R` with `[ContMDiffRing L n R]`, and
`f : C^n⟮I, M; J, N⟯`, `g : C^n⟮J, N; K, P⟯`,
`compRightRingHom R (g.comp f) = (compRightRingHom R f).comp (compRightRingHom R g)`. -/
@[simp]
lemma compRightRingHom_comp (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; K, P⟯) :
    compRightRingHom (L := L) R (g.comp f) =
      (compRightRingHom (L := L) R f).comp (compRightRingHom (L := L) R g) := by
  ext h x
  rfl

end Ring

section Algebra

variable (𝕜) (A : Type uA) [NormedRing A] [NormedAlgebra 𝕜 A]
  [ContMDiffRing 𝓘(𝕜, A) n A]

/-- For charted topological spaces `M, N` with normed models `I, J` over a nontrivially
normed field `𝕜`, a normed `𝕜`-algebra `A` with `[ContMDiffRing 𝓘(𝕜, A) n A]`, and
`f : C^n⟮I, M; J, N⟯`, the algebra homomorphism
`C^n⟮J, N; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] C^n⟮I, M; 𝓘(𝕜, A), A⟯` given by `g ↦ g.comp f`.
Its underlying ring map is `compRightRingHom A f`, and it also preserves constant scalars.
The scalar field and algebra are explicit arguments, as for continuous-map precomposition. -/
def compRightAlgHom (f : C^n⟮I, M; J, N⟯) :
    C^n⟮J, N; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] C^n⟮I, M; 𝓘(𝕜, A), A⟯ :=
  { compRightRingHom A f with commutes' _ := rfl }

/-- For the normed-field, charted-space and differentiable normed-algebra hypotheses of
`compRightAlgHom`, its underlying ring homomorphism is `compRightRingHom A f`. -/
@[simp]
lemma compRightAlgHom_toRingHom (f : C^n⟮I, M; J, N⟯) :
    (compRightAlgHom 𝕜 A f).toRingHom = compRightRingHom A f := rfl

/-- For the normed-field, charted-space and differentiable normed-algebra hypotheses of
`compRightAlgHom`, `compRightAlgHom 𝕜 A f g = g.comp f`. -/
@[simp]
lemma compRightAlgHom_apply (f : C^n⟮I, M; J, N⟯)
    (g : C^n⟮J, N; 𝓘(𝕜, A), A⟯) : compRightAlgHom 𝕜 A f g = g.comp f := rfl

/-- For a charted space `M` over a normed model `I` over a nontrivially normed field
`𝕜`, a normed `𝕜`-algebra `A`, and `[ContMDiffRing 𝓘(𝕜, A) n A]`, precomposition
by `id : C^n⟮I, M; I, M⟯` is `AlgHom.id 𝕜 C^n⟮I, M; 𝓘(𝕜, A), A⟯`. -/
@[simp]
lemma compRightAlgHom_id :
    compRightAlgHom 𝕜 A (ContMDiffMap.id : C^n⟮I, M; I, M⟯) =
      AlgHom.id 𝕜 C^n⟮I, M; 𝓘(𝕜, A), A⟯ := by
  ext g x
  rfl

/-- For the normed-field, charted-space and differentiable normed-algebra hypotheses of
`compRightAlgHom`, evaluation satisfies `compRightAlgHom 𝕜 A f g x = g (f x)`. -/
@[simp]
lemma compRightAlgHom_eval (f : C^n⟮I, M; J, N⟯)
    (g : C^n⟮J, N; 𝓘(𝕜, A), A⟯) (x : M) : compRightAlgHom 𝕜 A f g x = g (f x) := rfl

/-- For charted spaces `M, N, P` with normed models `I, J, K` over a nontrivially
normed field `𝕜`, a normed `𝕜`-algebra `A` with `[ContMDiffRing 𝓘(𝕜, A) n A]`,
`f : C^n⟮I, M; J, N⟯` and `g : C^n⟮J, N; K, P⟯`,
`compRightAlgHom 𝕜 A (g.comp f) = (compRightAlgHom 𝕜 A f).comp (compRightAlgHom 𝕜 A g)`. -/
@[simp]
lemma compRightAlgHom_comp (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; K, P⟯) :
    compRightAlgHom 𝕜 A (g.comp f) =
      (compRightAlgHom 𝕜 A f).comp (compRightAlgHom 𝕜 A g) := by
  ext h x
  rfl

end Algebra

end ContMDiffMap
