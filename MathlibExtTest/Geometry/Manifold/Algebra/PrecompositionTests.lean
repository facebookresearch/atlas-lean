/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Manifold.Algebra.Precomposition
import Mathlib.Tactic.NormNum

/-!
# Consumers of function-algebra precomposition

Independent model, carrier, scalar and algebra universes; all algebra-map laws;
identity and contravariant composition; the whole evaluation square; and a
nonlinear real function at orders `0` and `∞` distinguish precomposition from
postcomposition.
-/

noncomputable section

open scoped ContDiff Manifold

namespace MathlibExtTest.Geometry.Manifold.Algebra.PrecompositionTests

universe u𝕜 uE uF uH uH' uM uN uA uG uH'' uP

variable {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type uH} [TopologicalSpace H] {H' : Type uH'} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F H'}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N]
  {A : Type uA} [NormedRing A] [NormedAlgebra 𝕜 A]
  {n : WithTop ℕ∞} [ContMDiffRing 𝓘(𝕜, A) n A]

example (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; 𝓘(𝕜, A), A⟯) :
    ContMDiffMap.compRightAlgHom 𝕜 A f g = g.comp f :=
  ContMDiffMap.compRightAlgHom_apply 𝕜 A f g

-- No commutativity or manifold axiom is added to the target-ring interface.
example (f : C^n⟮I, M; J, N⟯) (g h : C^n⟮J, N; 𝓘(𝕜, A), A⟯)
    (r : 𝕜) (x : M) :
    ContMDiffMap.compRightAlgHom 𝕜 A f (r • g + h) x =
      r • g (f x) + h (f x) := rfl

example (f : C^n⟮I, M; J, N⟯) (g h : C^n⟮J, N; 𝓘(𝕜, A), A⟯) :
    ContMDiffMap.compRightAlgHom 𝕜 A f (g * h) =
      ContMDiffMap.compRightAlgHom 𝕜 A f g *
        ContMDiffMap.compRightAlgHom 𝕜 A f h :=
  (ContMDiffMap.compRightAlgHom 𝕜 A f).map_mul g h

example (f : C^n⟮I, M; J, N⟯) :
    ContMDiffMap.compRightAlgHom 𝕜 A f 1 = 1 ∧
      ContMDiffMap.compRightAlgHom 𝕜 A f 0 = 0 :=
  ⟨(ContMDiffMap.compRightAlgHom 𝕜 A f).map_one,
    (ContMDiffMap.compRightAlgHom 𝕜 A f).map_zero⟩

example : ContMDiffMap.compRightAlgHom 𝕜 A
    (ContMDiffMap.id : C^n⟮I, M; I, M⟯) = AlgHom.id 𝕜 C^n⟮I, M; 𝓘(𝕜, A), A⟯ :=
  ContMDiffMap.compRightAlgHom_id 𝕜 A

example (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; 𝓘(𝕜, A), A⟯) (x : M) :
    ContMDiffMap.compRightAlgHom 𝕜 A f g x = g (f x) :=
  ContMDiffMap.compRightAlgHom_eval 𝕜 A f g x

-- Equality of the complete evaluation algebra maps, not only their underlying functions.
example (f : C^n⟮I, M; J, N⟯) (x : M) :
    ((Pi.evalAlgHom 𝕜 (fun _ : M ↦ A) x).comp
      (ContMDiffMap.coeFnAlgHom : C^n⟮I, M; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] M → A)).comp
        (ContMDiffMap.compRightAlgHom 𝕜 A f) =
      (Pi.evalAlgHom 𝕜 (fun _ : N ↦ A) (f x)).comp
        (ContMDiffMap.coeFnAlgHom : C^n⟮J, N; 𝓘(𝕜, A), A⟯ →ₐ[𝕜] N → A) := by
  apply AlgHom.ext
  intro g
  rfl

variable {G : Type uG} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {H'' : Type uH''} [TopologicalSpace H''] {K : ModelWithCorners 𝕜 G H''}
  {P : Type uP} [TopologicalSpace P] [ChartedSpace H'' P]

example (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; K, P⟯) :
    ContMDiffMap.compRightAlgHom 𝕜 A (g.comp f) =
      (ContMDiffMap.compRightAlgHom 𝕜 A f).comp
        (ContMDiffMap.compRightAlgHom 𝕜 A g) :=
  ContMDiffMap.compRightAlgHom_comp 𝕜 A f g

example (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; K, P⟯)
    (h : C^n⟮K, P; 𝓘(𝕜, A), A⟯) :
    ContMDiffMap.compRightAlgHom 𝕜 A (g.comp f) h =
      ContMDiffMap.compRightAlgHom 𝕜 A f
        (ContMDiffMap.compRightAlgHom 𝕜 A g h) := rfl

-- Translation followed by squaring gives 4, not the postcomposition value 2.
example :
    let f : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := ContMDiffMap.id + ContMDiffMap.const 1
    let g : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := ContMDiffMap.id * ContMDiffMap.id
    ContMDiffMap.compRightAlgHom ℝ ℝ f g 1 = 4 := by
  change ((1 : ℝ) + 1) * (1 + 1) = 4
  norm_num

example :
    let f : C^0⟮𝓘(ℝ), ℝ; ℝ⟯ := ContMDiffMap.id + ContMDiffMap.const 1
    let g : C^0⟮𝓘(ℝ), ℝ; ℝ⟯ := ContMDiffMap.id * ContMDiffMap.id
    ContMDiffMap.compRightAlgHom ℝ ℝ f g 1 = 4 := by
  change ((1 : ℝ) + 1) * (1 + 1) = 4
  norm_num

example (f : C^n⟮I, M; J, N⟯) :
    (ContMDiffMap.compRightAlgHom 𝕜 A f).toRingHom =
      ContMDiffMap.compRightRingHom A f :=
  ContMDiffMap.compRightAlgHom_toRingHom 𝕜 A f

-- This ring target is only a charted topological semiring, not a normed algebra.
section Ring

variable {R : Type*} [Semiring R] [TopologicalSpace R]
  {ER : Type*} [NormedAddCommGroup ER] [NormedSpace 𝕜 ER]
  {HR : Type*} [TopologicalSpace HR] [ChartedSpace HR R]
  {L : ModelWithCorners 𝕜 ER HR} [ContMDiffRing L n R]

example (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; L, R⟯) :
    ContMDiffMap.compRightRingHom R f g = g.comp f :=
  ContMDiffMap.compRightRingHom_apply R f g

example (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; L, R⟯) (x : M) :
    ContMDiffMap.compRightRingHom R f g x = g (f x) :=
  ContMDiffMap.compRightRingHom_eval R f g x

example : ContMDiffMap.compRightRingHom R (ContMDiffMap.id : C^n⟮I, M; I, M⟯) =
    RingHom.id C^n⟮I, M; L, R⟯ := ContMDiffMap.compRightRingHom_id R

example (f : C^n⟮I, M; J, N⟯) (g : C^n⟮J, N; K, P⟯) :
    ContMDiffMap.compRightRingHom (L := L) R (g.comp f) =
      (ContMDiffMap.compRightRingHom (L := L) R f).comp
        (ContMDiffMap.compRightRingHom (L := L) R g) :=
  ContMDiffMap.compRightRingHom_comp R f g

end Ring

section Restriction

variable {R : Type*} [Ring R] [TopologicalSpace R]
  {ER : Type*} [NormedAddCommGroup ER] [NormedSpace 𝕜 ER]
  {HR : Type*} [TopologicalSpace HR] [ChartedSpace HR R]
  {L : ModelWithCorners 𝕜 ER HR} [ContMDiffRing L n R]

-- Mathlib's restriction homomorphism is literally the precomposition special case.
example {U V : TopologicalSpace.Opens N} (h : U ≤ V) :
    ContMDiffMap.compRightRingHom (L := L) R
      (⟨Set.inclusion h, contMDiff_inclusion h⟩ : C^n⟮J, U; J, V⟯) =
        ContMDiffMap.restrictRingHom J L R h := by
  ext g x
  rfl

end Restriction

end MathlibExtTest.Geometry.Manifold.Algebra.PrecompositionTests
