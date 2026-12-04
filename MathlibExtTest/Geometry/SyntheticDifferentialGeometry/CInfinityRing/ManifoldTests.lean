/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Manifold
import Mathlib.Tactic.NormNum

/-!
# Consumers of C∞-rings of smooth functions

The generic clients use independent manifold and model universes, with only charted-space
hypotheses. The concrete clients distinguish shift-then-square from square-then-shift,
check both algebra-comparison directions, and compare C∞-pullback and evaluation with
the pointwise real-algebra maps.
-/

noncomputable section

open scoped ContDiff Manifold
open SyntheticDifferentialGeometry SyntheticDifferentialGeometry.CInfinityRing

namespace MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.ManifoldTests

universe uE uF uG uH uH' uH'' uM uN uP

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type uG} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H : Type uH} [TopologicalSpace H] {H' : Type uH'} [TopologicalSpace H']
  {H'' : Type uH''} [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {K : ModelWithCorners ℝ G H''}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N]
  {P : Type uP} [TopologicalSpace P] [ChartedSpace H'' P]

example {n : ℕ} (f : SmoothOperation n) (g : Fin n → smoothFunctions I M) (x : M) :
    (smoothFunctions I M).eval f g x = f (WithLp.toLp 2 (fun i ↦ g i x)) :=
  smoothFunctions_eval I M f g x

-- The empty tuple gives the nullary real constant as a constant smooth function.
example (r : ℝ) (x : M) : (smoothFunctions I M).scalar r x = r := rfl

example (f : C^∞⟮I, M; ℝ⟯) :
    smoothFunctionsAlgEquiv I M ((smoothFunctionsAlgEquiv I M).symm f) = f :=
  (smoothFunctionsAlgEquiv I M).apply_symm_apply f

example (f : smoothFunctions I M) :
    (smoothFunctionsAlgEquiv I M).symm (smoothFunctionsAlgEquiv I M f) = f :=
  (smoothFunctionsAlgEquiv I M).symm_apply_apply f

example (r : ℝ) (f g : smoothFunctions I M) (x : M) :
    smoothFunctionsAlgEquiv I M (r • f + g) x = r * f x + g x := rfl

example (f : C^∞⟮I, M; J, N⟯) (g : smoothFunctions J N) (x : M) :
    pullback f g x = g (f x) := pullback_apply f g x

example (f : C^∞⟮I, M; J, N⟯) (g : smoothFunctions J N) :
    smoothFunctionsAlgEquiv I M ((pullback f).toAlgHom g) =
      ContMDiffMap.compRightAlgHom ℝ ℝ f (smoothFunctionsAlgEquiv J N g) :=
  pullback_algebraComparison f g

example : pullback (ContMDiffMap.id : C^∞⟮I, M; I, M⟯) = Hom.id (smoothFunctions I M) :=
  pullback_id

example (f : C^∞⟮I, M; J, N⟯) (g : C^∞⟮J, N; K, P⟯) :
    pullback (g.comp f) = (pullback f).comp (pullback g) := pullback_comp f g

example (x : M) (g : smoothFunctions I M) : evaluation x g = g x := evaluation_apply x g

example (f : C^∞⟮I, M; J, N⟯) (x : M) :
    (evaluation x).comp (pullback f) = evaluation (f x) := evaluation_pullback f x

example (x : M) (g : smoothFunctions I M) :
    realAlgEquiv ((evaluation x : Hom (smoothFunctions I M) real).toAlgHom g) =
      ContMDiffMap.evalRingHom x (smoothFunctionsAlgEquiv I M g) :=
  evaluation_algebraComparison x g

private def realSquare : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := ContMDiffMap.id * ContMDiffMap.id
private def realShift : C^∞⟮𝓘(ℝ), ℝ; ℝ⟯ := ContMDiffMap.id + ContMDiffMap.const 1

example : pullback realShift (show smoothFunctions 𝓘(ℝ) ℝ from realSquare) 2 = 9 := by
  change ((2 : ℝ) + 1) * (2 + 1) = 9
  norm_num

example : pullback realSquare (show smoothFunctions 𝓘(ℝ) ℝ from realShift) 2 = 5 := by
  change (2 : ℝ) * 2 + 1 = 5
  norm_num

example : (pullback realShift).comp (pullback realSquare)
    (show smoothFunctions 𝓘(ℝ) ℝ from ContMDiffMap.id) 2 = 9 := by
  change ((2 : ℝ) + 1) * (2 + 1) = 9
  norm_num

example : (pullback realSquare).comp (pullback realShift)
    (show smoothFunctions 𝓘(ℝ) ℝ from ContMDiffMap.id) 2 = 5 := by
  change (2 : ℝ) * 2 + 1 = 5
  norm_num

example : smoothFunctionsAlgEquiv 𝓘(ℝ) ℝ
    ((pullback realShift).toAlgHom (show smoothFunctions 𝓘(ℝ) ℝ from realSquare)) 2 = 9 := by
  change ((2 : ℝ) + 1) * (2 + 1) = 9
  norm_num

example : (smoothFunctionsAlgEquiv 𝓘(ℝ) ℝ).symm realSquare 3 = 9 := by
  change (3 : ℝ) * 3 = 9
  norm_num

example : smoothFunctionsAlgEquiv 𝓘(ℝ) ℝ
    ((smoothFunctionsAlgEquiv 𝓘(ℝ) ℝ).symm realSquare) 3 = 9 := by
  change (3 : ℝ) * 3 = 9
  norm_num

example : evaluation (I := 𝓘(ℝ)) 3 (show smoothFunctions 𝓘(ℝ) ℝ from realSquare) =
    (9 : ℝ) := by
  change (3 : ℝ) * 3 = 9
  norm_num

example : (evaluation (I := 𝓘(ℝ)) 2).comp (pullback realShift)
    (show smoothFunctions 𝓘(ℝ) ℝ from realSquare) = (9 : ℝ) := by
  change ((2 : ℝ) + 1) * (2 + 1) = 9
  norm_num

end MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.ManifoldTests
