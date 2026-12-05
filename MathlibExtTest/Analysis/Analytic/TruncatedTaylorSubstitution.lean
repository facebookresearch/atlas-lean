/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Basic.Real.Basic
import MathlibExt.Analysis.Analytic.TruncatedTaylorSubstitution

/-!
# Mixed-monomial consumers of analytic Taylor substitution

The two-variable map `(s,t) ↦ st` is analytic at every real point. Its mixed monomial vanishes
in first order but survives in second order. These examples also compose it with squaring and
change the coefficient algebra by truncating from order two to order one.
-/

noncomputable section

open scoped Topology

open analyticAtSubalgebra (coordinate pullback)
open MvPolynomial (TruncatedTotalDegree)
open MvPolynomial.TruncatedTotalDegree

namespace TruncatedTaylorSubstitutionTest

private def mixed (z : Fin 2 → ℝ) (_ : Unit) : ℝ := z 0 * z 1

private lemma mixed_analytic (x : Fin 2 → ℝ) : AnalyticAt ℝ mixed x := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact (coordinate x 0).property.mul (coordinate x 1).property

private lemma mixed_pullback (x : Fin 2 → ℝ) :
    pullback ℝ (mixed_analytic x) (coordinate (mixed x) ()) = coordinate x 0 * coordinate x 1 :=
  Subtype.ext rfl

private lemma mixed_substitution (k : ℕ) :
    analyticSubstitution (mixed_analytic 0) k (X ()) =
      (X 0 * X 1 : TruncatedTotalDegree (Fin 2) ℝ k) := by
  rw [analyticSubstitution_X, mixed_pullback, map_mul]
  simp [coordinate, mixed]

example : analyticSubstitution (mixed_analytic 0) 1 (X ()) = 0 := by
  rw [mixed_substitution, X_mul_X_eq_zero]

example : analyticSubstitution (mixed_analytic 0) 2 (X ()) ≠ 0 := by
  rw [mixed_substitution]
  exact X_mul_X_ne_zero le_rfl 0 1

example : truncate (show 1 ≤ 2 by decide) (analyticSubstitution (mixed_analytic 0) 2 (X ())) =
    analyticSubstitution (mixed_analytic 0) 1 (X ()) := by
  have h := DFunLike.congr_fun
    (truncate_comp_analyticSubstitution (mixed_analytic 0) (show 1 ≤ 2 by decide)) (X ())
  simpa only [AlgHom.comp_apply, truncate_X] using h

private def localMixed (z : Fin 2 → ℝ) : Unit → ℝ := by
  classical
  exact if z ∈ Metric.ball 0 1 then mixed z else 0

private lemma localMixed_agrees : mixed =ᶠ[𝓝 (0 : Fin 2 → ℝ)] localMixed := by
  have h : ∀ᶠ z : Fin 2 → ℝ in 𝓝 0, z ∈ Metric.ball (0 : Fin 2 → ℝ) 1 :=
    Metric.ball_mem_nhds 0 zero_lt_one
  filter_upwards [h] with z hz
  classical
  simp [localMixed, hz]

/-- Changing the map outside a neighborhood of the origin does not change its substitution. -/
example : analyticSubstitution ((mixed_analytic 0).congr localMixed_agrees) 2 (X ()) =
    (X 0 * X 1 : TruncatedTotalDegree (Fin 2) ℝ 2) := by
  rw [← analyticSubstitution_congr (mixed_analytic 0) _ localMixed_agrees 2]
  exact mixed_substitution 2

private def square (z : Unit → ℝ) (_ : Unit) : ℝ := z () ^ 2

private lemma square_analytic (x : Unit → ℝ) : AnalyticAt ℝ square x := by
  apply analyticAt_pi_iff.mpr
  intro i
  exact (coordinate x ()).property.pow 2

example : analyticSubstitution ((square_analytic (mixed 0)).comp (mixed_analytic 0)) 2 =
    (analyticSubstitution (mixed_analytic 0) 2).comp
      (analyticSubstitution (square_analytic (mixed 0)) 2) :=
  analyticSubstitution_comp _ _ _

private abbrev J (k : ℕ) := TruncatedTotalDegree (Fin 2) ℝ k

private def coords (k : ℕ) : Fin 2 → J k := X

private lemma mixed_pushforward (k : ℕ) :
    (augmentation (R := ℝ)).analyticTaylorPushforward
      (ker_augmentation_pow_succ (σ := Fin 2) (R := ℝ) (k := k)) (coords k)
      (mixed_analytic _) () = coords k 0 * coords k 1 := by
  rw [AlgHom.analyticTaylorPushforward, mixed_pullback, map_mul]
  simp [coordinate]

example : (augmentation (R := ℝ)).analyticTaylorPushforward
    (ker_augmentation_pow_succ (σ := Fin 2) (R := ℝ) (k := 2)) (coords 2) (mixed_analytic _) () ≠
    0 := by
  rw [mixed_pushforward]
  exact X_mul_X_ne_zero le_rfl 0 1

private def drop : J 2 →ₐ[ℝ] J 1 := truncate (by decide)

private lemma drop_augmentation (a : J 2) : augmentation (drop a) = augmentation a :=
  DFunLike.congr_fun (augmentation_comp_truncate (R := ℝ) (σ := Fin 2) (show 1 ≤ 2 by decide)) a

example : drop ((augmentation (R := ℝ)).analyticTaylorPushforward
      (ker_augmentation_pow_succ (k := 2)) (coords 2) (mixed_analytic _) ()) =
    (augmentation (R := ℝ)).analyticTaylorPushforward
      (ker_augmentation_pow_succ (k := 1)) (fun i ↦ drop (coords 2 i)) (mixed_analytic _) () :=
  AlgHom.map_analyticTaylorPushforward _ _ _ _ _ _ _ drop_augmentation ()

example : drop ((augmentation (R := ℝ)).analyticTaylorPushforward
    (ker_augmentation_pow_succ (k := 2)) (coords 2) (mixed_analytic _) ()) = 0 := by
  rw [mixed_pushforward, map_mul]
  change (truncate (show 1 ≤ 2 by decide) (X (0 : Fin 2))) *
    (truncate (show 1 ≤ 2 by decide) (X (1 : Fin 2))) = 0
  rw [truncate_X, truncate_X, X_mul_X_eq_zero]

example (f : analyticAtSubalgebra ℝ (Unit → ℝ) ℝ (mixed (fun i ↦ augmentation (coords 2 i)))) :
    let ε : J 2 →ₐ[ℝ] ℝ := augmentation
    let h := ker_augmentation_pow_succ (σ := Fin 2) (R := ℝ) (k := 2)
    ε.analyticTaylorEval h (ε.analyticTaylorPushforward h (coords 2) (mixed_analytic _))
      ⟨f.val, by simpa only [AlgHom.augmentation_analyticTaylorPushforward] using f.property⟩ =
    ε.analyticTaylorEval h (coords 2) (pullback ℝ (mixed_analytic _) f) :=
  AlgHom.analyticTaylorEval_pullback _ _ _ _ f

end TruncatedTaylorSubstitutionTest
