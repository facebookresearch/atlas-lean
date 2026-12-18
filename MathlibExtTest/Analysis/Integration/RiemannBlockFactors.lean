/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RiemannBlockFactors
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory BoxIntegral RiemannBlockFactors

local notation "RI" => IntegrationParams.Riemann
local notation "V" => BoxAdditiveMap.volume

private def lineBox {a b : ℝ} (h : a < b) : Box Unit := ⟨fun _ => a, fun _ => b, fun _ => h⟩

private theorem interval_factor {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : HasIntegral (lineBox hab) RI (fun x => f (x ())) V
      (∫ t in a..b, f t) := by
  have he : ContinuousOn (fun x : Unit → ℝ => f (x ())) (Box.Icc (lineBox hab)) :=
    hf.comp (continuous_apply ()).continuousOn (fun _ hx => ⟨hx.1 (), hx.2 ()⟩)
  have h := he.hasBoxIntegral volume RI
  let e := MeasurableEquiv.funUnique Unit ℝ
  have hp : e ⁻¹' Ioc a b = (lineBox hab : Set (Unit → ℝ)) := by
    ext x; change x () ∈ Ioc a b ↔ ∀ i : Unit, x i ∈ Ioc a b
    exact ⟨fun h i => by cases i; exact h, fun h => h ()⟩
  have H := (volume_preserving_funUnique Unit ℝ).setIntegral_preimage_emb e.measurableEmbedding
    f (Ioc a b)
  rw [hp] at H; rw [intervalIntegral.integral_of_le hab.le, ← H]; exact h

-- Jiří Lebl, Basic Analysis II, v6.3, §10.2, Exercise 10.2.5, p. 107, https://www.jirka.org/ra/.
-- The two factors on the right are ordinary interval integrals on possibly different intervals.
example {a b c d : ℝ} (hab : a < b) (hcd : c < d) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc c d)) :
    HasIntegral ((lineBox hab).blockProd (lineBox hcd)) RI
      (fun z => f (z (.inl ())) * g (z (.inr ()))) V
      ((∫ t in a..b, f t) * ∫ t in c..d, g t) :=
  product (R := lineBox hab) (S := lineBox hcd) (f := fun x : Unit → ℝ => f (x ()))
    (g := fun y : Unit → ℝ => g (y ())) (a := ∫ t in a..b, f t) (b := ∫ t in c..d, g t)
    (interval_factor hab hf) (interval_factor hcd hg)

-- Exercise 10.2.7 on the same page: a dummy interval contributes exactly its width.
-- Here f is only tagged Riemann integrable, and the first block need not be one-dimensional.
example {ι : Type} [Fintype ι] {R : Box ι} {f : (ι → ℝ) → ℝ} {A c d : ℝ}
    (hf : HasIntegral R RI f V A) (hcd : c < d) :
    HasIntegral (R.blockProd (lineBox hcd)) RI (fun z => f (z ∘ Sum.inl)) V ((d - c) * A) := by
  have h1 : HasIntegral (lineBox hcd) RI (fun _ => (1 : ℝ)) V (d - c) := by
    simpa [BoxAdditiveMap.volume_apply, lineBox] using
      (hasIntegral_const (I := lineBox hcd) (l := RI) (vol := V) (1 : ℝ))
  simpa only [mul_one, mul_comm A] using product hf h1

-- From a tagged integral alone, the absolute value is Lebesgue integrable on the half-open box
-- and the Lebesgue integral of the original function has the prescribed value.
example {ι : Type} [Fintype ι] {R : Box ι} {f : (ι → ℝ) → ℝ} {A : ℝ}
    (hf : HasIntegral R RI f V A) : IntegrableOn (fun x => |f x|) (R : Set (ι → ℝ)) volume ∧
      (∫ x in R, f x) = A := by
  obtain ⟨hi, he⟩ := integrableOn_and_integral_eq_of_integrable_riemann hf.integrable
  exact ⟨hi.abs, he.symm.trans hf.integral_eq⟩

-- A positive-width dummy block cannot rescue the unbounded reciprocal function on (0,1].
private def unitBox : Box Unit := lineBox (show (0 : ℝ) < 1 from zero_lt_one)

example {κ : Type} [Fintype κ] (S : Box κ) :
    ¬ BoxIntegral.Integrable (unitBox.blockProd S) RI (fun z => (z (.inl ()))⁻¹) V := by
  intro h; have hf := (lift_iff unitBox S (fun x => (x ())⁻¹)).mp h
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_integrable_riemann hf
  let t := (|C| + 1)⁻¹
  have ht : 0 < t := inv_pos.mpr (by positivity)
  have hle : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg C])
  have H := hC (fun _ => t) ⟨fun _ => ht.le, fun _ => hle⟩
  change |t⁻¹| ≤ C at H
  rw [abs_of_pos (inv_pos.mpr ht), show t⁻¹ = |C| + 1 from inv_inv _] at H
  linarith [le_abs_self C]

-- The forward half of the equivalence also applies to an arbitrary finite dummy block.
example {ι κ : Type} [Fintype ι] [Fintype κ] {R : Box ι} (S : Box κ) {f : (ι → ℝ) → ℝ}
    (hf : BoxIntegral.Integrable R RI f V) :
    BoxIntegral.Integrable (R.blockProd S) RI (fun z => f (z ∘ Sum.inl)) V :=
  (lift_iff R S f).mpr hf
