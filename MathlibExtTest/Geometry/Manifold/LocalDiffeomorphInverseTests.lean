/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Geometry.Manifold.LocalDiffeomorphInverse

/-!
# Consumers of manifold inverse-on-range and ball lifts

The field, models and three charted spaces have independent universes. Inverse smoothness
requires injectivity but no surjectivity; the actual lifted maps satisfy their pointwise
composite and uniqueness laws. Local ball lifting permits arbitrary real inner-product
spaces and no global injectivity. The concrete site's tests additionally exercise these
APIs through proper ball images and nontrivial cover refinements.
-/

noncomputable section

open Set
open scoped ContDiff Manifold

namespace MathlibExtTest.Geometry.Manifold.LocalDiffeomorphInverseTests

universe u𝕜 uE uF uG uH uH' uH'' uM uN uP

variable {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type uG} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H : Type uH} [TopologicalSpace H] {H' : Type uH'} [TopologicalSpace H']
  {H'' : Type uH''} [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {K : ModelWithCorners 𝕜 G H''}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type uP} [TopologicalSpace P] [ChartedSpace H'' P]
  {n : WithTop ℕ∞} {f : M → N}
  (hf : IsLocalDiffeomorph I J n f) (hinj : Function.Injective f)

example {y : N} (hy : y ∈ Set.range f) : ContMDiffAt J I n (Function.invFun f) y :=
  hf.contMDiffAt_invFun_range hinj hy

example : ContMDiffOn J I n (Function.invFun f) (Set.range f) :=
  hf.contMDiffOn_invFun_range hinj

example (g : C^n⟮K, P; J, N⟯) (hg : ∀ x, g x ∈ Set.range f) (x : P) :
    f (hf.lift hinj g hg x) = g x := hf.lift_apply_comp hinj g hg x

example (g : C^n⟮K, P; J, N⟯) (hg : ∀ x, g x ∈ Set.range f)
    (h : C^n⟮K, P; I, M⟯) (hh : ∀ x, f (h x) = g x) : h = hf.lift hinj g hg :=
  hf.lift_unique hinj g hg h hh

-- The inverse-on-range lift of the original map is the identity map.
example (g : C^n⟮I, M; J, N⟯) (h : IsLocalDiffeomorph I J n g)
    (hi : Function.Injective g) : h.lift hi g (fun x ↦ ⟨x, rfl⟩) = ContMDiffMap.id :=
  (h.lift_unique hi g (fun x ↦ ⟨x, rfl⟩) ContMDiffMap.id (fun _ ↦ rfl)).symm

section RealBall

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {m : ℕ∞}

-- Lifting through the identity is local for any real inner-product space and any order.
example (g : C^m⟮𝓘(ℝ, V), V; 𝓘(ℝ), ℝ⟯) (x : V) :
    ∃ r : ℝ, 0 < r ∧ ∃ q : C^m⟮𝓘(ℝ, V), V; 𝓘(ℝ), ℝ⟯,
      ∀ z, g (OpenPartialHomeomorph.univBall x r z) = q z :=
  ((Diffeomorph.refl 𝓘(ℝ) ℝ m).isLocalDiffeomorph (g x)).exists_ballLift g x rfl

end RealBall

end MathlibExtTest.Geometry.Manifold.LocalDiffeomorphInverseTests
