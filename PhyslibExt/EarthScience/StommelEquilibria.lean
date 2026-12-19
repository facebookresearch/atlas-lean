/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.EarthScience.StommelReducedDynamics
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equilibria of the reduced Stommel two-box model

## i. Overview

In the reduced dynamics the transport changes sign at salinity contrast one.
The two quadratics on either side must be solved on their own domains: a real
root of a quadratic need not be an equilibrium of the model.

## ii. Key results

We classify the nonnegative equilibria, locate the open interval of three distinct
roots and compute the first two derivatives of the drift at the upper fold.
These results concern the frozen vector field, not convergence of trajectories.

## iii. References

The model and conventions are those of `EarthScience.stommel_nondimensional_reduced_dynamics`.
The equilibrium and derivative calculations below are derived directly from that equation.
-/

@[expose] public section

namespace EarthScience

open Filter Topology

namespace Stommel

/-- The reduced rate of change of the salinity contrast for parameter `l` and forcing `m`. -/
noncomputable def drift (l m y : ℝ) := m - y * (1 + l * |1 - y|)

/-- Vertex of the thermal forcing parabola, on the thermal side when `1 < l`. -/
noncomputable def turningPoint (l : ℝ) := (1 + l) / (2 * l)

/-- Value of the thermal forcing parabola at its vertex, for positive `l`. -/
noncomputable def foldForcing (l : ℝ) := (1 + l) ^ 2 / (4 * l)

/-- Smaller quadratic root on the thermal branch, before checking its domain. -/
noncomputable def lowerRoot (l m : ℝ) :=
  (1 + l - Real.sqrt ((1 + l) ^ 2 - 4 * l * m)) / (2 * l)

/-- Larger quadratic root on the thermal branch, before checking its domain. -/
noncomputable def upperRoot (l m : ℝ) :=
  (1 + l + Real.sqrt ((1 + l) ^ 2 - 4 * l * m)) / (2 * l)

/-- Larger quadratic root on the haline branch, before checking its domain. -/
noncomputable def halineRoot (l m : ℝ) :=
  (l - 1 + Real.sqrt ((l - 1) ^ 2 + 4 * l * m)) / (2 * l)

variable {l m y : ℝ}

private lemma thermal (hl : 0 < l) (hy : y ≤ 1) :
    drift l m y = 0 ↔ m ≤ foldForcing l ∧ (y = lowerRoot l m ∨ y = upperRoot l m) := by
  let d := (1 + l) ^ 2 - 4 * l * m
  have disc : m ≤ foldForcing l ↔ 0 ≤ d := by
    rw [foldForcing, le_div_iff₀ (by positivity)]
    unfold d
    constructor <;> intro h <;> linarith
  have identity : (2 * l * y - (1 + l)) ^ 2 - d = 4 * l * drift l m y := by
    rw [drift, abs_of_nonneg (sub_nonneg.mpr hy)]
    unfold d
    ring
  have hp : 0 < 2 * l := by positivity
  rw [disc, lowerRoot, upperRoot, eq_div_iff hp.ne', eq_div_iff hp.ne']
  constructor
  · intro h
    have e : (2 * l * y - (1 + l)) ^ 2 = d := by rw [h] at identity; linarith
    have hd : 0 ≤ d := e ▸ sq_nonneg _
    refine ⟨hd, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (e.trans (Real.sq_sqrt hd).symm) with he | he
    · right
      change y * (2 * l) = 1 + l + Real.sqrt d
      linarith only [he]
    · left
      change y * (2 * l) = 1 + l - Real.sqrt d
      linarith only [he]
  · rintro ⟨hd, roots⟩
    have e : (2 * l * y - (1 + l)) ^ 2 = (Real.sqrt d) ^ 2 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mpr
      unfold d
      rcases roots with h | h
      · right; linarith only [h]
      · left; linarith only [h]
    rw [Real.sq_sqrt hd] at e
    have hz : 4 * l * drift l m y = 0 := by linarith only [identity, e]
    exact (mul_eq_zero.mp hz).resolve_left (by positivity)

private lemma haline (hl : 0 < l) (hm : 0 ≤ m) (hy : 1 ≤ y) :
    drift l m y = 0 ↔ y = halineRoot l m := by
  have pos : 0 ≤ 2 * l * y - (l - 1) := by nlinarith
  have h : 0 ≤ (l - 1) ^ 2 + 4 * l * m := by positivity
  have e : (2 * l * y - (l - 1)) ^ 2 - ((l - 1) ^ 2 + 4 * l * m) =
      -(4 * l) * drift l m y := by
    rw [drift, abs_of_nonpos (sub_nonpos.mpr hy)]
    ring
  rw [halineRoot, eq_div_iff (by positivity : 2 * l ≠ 0)]
  have key := sq_eq_sq₀ pos (Real.sqrt_nonneg ((l - 1) ^ 2 + 4 * l * m))
  rw [Real.sq_sqrt h] at key
  constructor
  · intro hg
    rw [hg] at e
    have he := key.mp (by linarith only [e])
    linarith only [he]
  · intro hr
    have he := key.mpr (by linarith only [hr])
    exact (mul_eq_zero.mp (show -(4 * l) * drift l m y = 0 by linarith only [e, he])).resolve_left
      (by simp [hl.ne'])

private lemma highSide (hl : 0 < l) (hm : 0 ≤ m) :
    (1 ≤ halineRoot l m ↔ 1 ≤ m) ∧ (1 < halineRoot l m ↔ 1 < m) := by
  have ha : 0 ≤ l + 1 := by positivity
  have hb : 0 ≤ (l - 1) ^ 2 + 4 * l * m := by positivity
  have hp : 0 < 2 * l := by positivity
  unfold halineRoot
  rw [le_div_iff₀ hp, lt_div_iff₀ hp]
  constructor
  · have key := Real.le_sqrt ha hb
    constructor
    · intro h
      have h' := key.mp (by linarith only [h])
      nlinarith only [h', hl]
    · intro h
      have h' := key.mpr (by nlinarith)
      linarith only [h']
  · have key := Real.lt_sqrt (y := (l - 1) ^ 2 + 4 * l * m) ha
    constructor
    · intro h
      have h' := key.mp (by linarith only [h])
      nlinarith only [h', hl]
    · intro h
      have h' := key.mpr (by nlinarith)
      linarith only [h']

private lemma lowSide (hl : 0 < l) (hm : 0 ≤ m) (hd : m ≤ foldForcing l) :
    0 ≤ lowerRoot l m ∧ (lowerRoot l m ≤ 1 ↔ m ≤ 1 ∨ 1 < l) ∧
    (upperRoot l m ≤ 1 ↔ 1 ≤ l ∧ 1 ≤ m) := by
  have pos : 0 < 2 * l := by positivity
  rw [foldForcing, le_div_iff₀ (by positivity)] at hd
  have d : 0 ≤ (1 + l) ^ 2 - 4 * l * m := by linarith
  have hs := Real.sqrt_nonneg ((1 + l) ^ 2 - 4 * l * m)
  unfold lowerRoot upperRoot
  rw [le_div_iff₀ pos, div_le_iff₀ pos, div_le_iff₀ pos]
  refine ⟨?_, ?_, ?_⟩
  · have h := (Real.sqrt_le_iff (x := (1 + l) ^ 2 - 4 * l * m) (y := 1 + l)).mpr
      ⟨by positivity, by nlinarith⟩
    linarith only [h]
  · rcases le_or_gt l 1 with h | h
    · have e := Real.le_sqrt (sub_nonneg.mpr h) d
      constructor
      · intro he
        have h' := e.mp (by linarith only [he])
        left; nlinarith only [h', hl]
      · rintro (he | he)
        · have h' := e.mpr (by nlinarith)
          linarith only [h']
        · exact (h.not_gt he).elim
    · exact iff_of_true (by linarith) (Or.inr h)
  · have e := Real.sqrt_le_iff (x := (1 + l) ^ 2 - 4 * l * m) (y := l - 1)
    constructor
    · intro h
      obtain ⟨ha, hb⟩ := e.mp (by linarith only [h])
      exact ⟨by linarith only [ha], by nlinarith only [hb, hl]⟩
    · rintro ⟨ha, hb⟩
      have h := e.mpr ⟨by linarith, by nlinarith⟩
      linarith only [h]

end Stommel

open Stommel

/-- All real zeros of the reduced Stommel drift for `l > 0` and `m ≥ 0`.
The three alternatives use the lower thermal, upper thermal and haline
quadratic roots, respectively. The roots need not be distinct at a threshold. -/
theorem stommel_equilibria_iff {l m y : ℝ} (hl : 0 < l) (hm : 0 ≤ m) :
    drift l m y = 0 ↔
      (m ≤ foldForcing l ∧ (m ≤ 1 ∨ 1 < l) ∧ y = lowerRoot l m) ∨
      (m ≤ foldForcing l ∧ 1 ≤ l ∧ 1 ≤ m ∧ y = upperRoot l m) ∨
      (1 ≤ m ∧ y = halineRoot l m) := by
  constructor
  · intro h
    rcases le_total y 1 with lo | hi
    · obtain ⟨hd, h₁ | h₂⟩ := (thermal hl lo).mp h
      · exact Or.inl ⟨hd, (lowSide hl hm hd).2.1.mp (h₁ ▸ lo), h₁⟩
      · obtain ⟨a, b⟩ := (lowSide hl hm hd).2.2.mp (h₂ ▸ lo)
        exact Or.inr (Or.inl ⟨hd, a, b, h₂⟩)
    · have e := (haline hl hm hi).mp h
      exact Or.inr (Or.inr ⟨(highSide hl hm).1.mp (e ▸ hi), e⟩)
  · rintro (⟨hd, h, rfl⟩ | ⟨hd, a, b, rfl⟩ | ⟨h, rfl⟩)
    · exact (thermal hl ((lowSide hl hm hd).2.1.mpr h)).mpr ⟨hd, Or.inl rfl⟩
    · exact (thermal hl ((lowSide hl hm hd).2.2.mpr ⟨a, b⟩)).mpr ⟨hd, Or.inr rfl⟩
    · exact (haline hl hm ((highSide hl hm).1.mpr h)).mpr rfl

private lemma thermalDeriv {l m y : ℝ} (hy : y < 1) :
    HasDerivAt (drift l m) (2 * l * y - (1 + l)) y := by
  have h := ((hasDerivAt_id' y).mul
    ((((hasDerivAt_id' y).const_sub 1).const_mul l).const_add 1)).const_sub m
  apply (h.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hy] with z hz
  simp only [drift, abs_of_nonneg (sub_nonneg.mpr (le_of_lt hz)), Pi.mul_apply]

private lemma halineDeriv {l m y : ℝ} (hy : 1 < y) :
    HasDerivAt (drift l m) (l - 1 - 2 * l * y) y := by
  have h := ((hasDerivAt_id' y).mul
    ((((hasDerivAt_id' y).sub_const 1).const_mul l).const_add 1)).const_sub m
  apply (h.congr_deriv (by ring)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with z hz
  simp only [drift, abs_of_nonpos (sub_nonpos.mpr (le_of_lt hz)), neg_sub, Pi.mul_apply]

/-- For `l > 1` the thermal roots coalesce strictly between one half and one at
the fold forcing. The drift vanishes there with first derivative zero and second
derivative `2l`, and the haline root remains strictly above one. -/
theorem stommel_fold_derivatives {l : ℝ} (hl : 1 < l) :
    let c := turningPoint l
    let m := foldForcing l
    1 / 2 < c ∧ c < 1 ∧ 1 < m ∧ lowerRoot l m = c ∧ upperRoot l m = c ∧
    drift l m c = 0 ∧ HasDerivAt (drift l m) 0 c ∧ HasDerivAt (deriv (drift l m)) (2 * l) c ∧
    1 < halineRoot l m := by
  intro c m
  have h : 0 < l := by linarith
  have hc : c < 1 := by
    unfold c turningPoint
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hm : 1 < m := by
    unfold m foldForcing
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hl.ne')]
  have hd : (1 + l) ^ 2 - 4 * l * m = 0 := by
    unfold m foldForcing
    rw [mul_div_cancel₀ _ (by positivity), sub_self]
  have ha : lowerRoot l m = c := by simp [lowerRoot, hd, c, turningPoint]
  have hb : upperRoot l m = c := by simp [upperRoot, hd, c, turningPoint]
  refine ⟨?_, hc, hm, ha, hb, ?_, ?_, ?_, (highSide h (by linarith : 0 ≤ m)).2.mpr hm⟩
  · unfold c turningPoint
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · exact (thermal h hc.le).mpr ⟨le_rfl, Or.inl ha.symm⟩
  · apply (thermalDeriv hc).congr_deriv
    unfold c turningPoint
    rw [mul_div_cancel₀ _ (by positivity), sub_self]
  · have dh := ((hasDerivAt_id' c).const_mul (2 * l)).sub_const (1 + l)
    apply (dh.congr_deriv (mul_one _)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hc] with z hz
    exact (thermalDeriv (show z < 1 from hz)).deriv

/-- In the open three-root regime the two thermal roots straddle the vertex and
lie strictly between zero and one. The haline root exceeds one. The drift derivatives
at these three roots are respectively the negative and positive thermal discriminant
roots and the negative haline discriminant root. -/
theorem stommel_branch_derivatives {l m : ℝ} (hl : 1 < l) (hm : 1 < m)
    (hfold : m < foldForcing l) :
    let a := lowerRoot l m
    let b := upperRoot l m
    let c := halineRoot l m
    0 < a ∧ a < turningPoint l ∧ turningPoint l < b ∧ b < 1 ∧ 1 < c ∧
    HasDerivAt (drift l m) (-Real.sqrt ((1 + l) ^ 2 - 4 * l * m)) a ∧
    HasDerivAt (drift l m) (Real.sqrt ((1 + l) ^ 2 - 4 * l * m)) b ∧
    HasDerivAt (drift l m) (-Real.sqrt ((l - 1) ^ 2 + 4 * l * m)) c := by
  intro a b c
  have h : 0 < l := by linarith
  have pos : 0 < 2 * l := by positivity
  rw [foldForcing, lt_div_iff₀ (by positivity)] at hfold
  have hd : 0 < (1 + l) ^ 2 - 4 * l * m := by linarith
  have hs := Real.sqrt_pos.2 hd
  have lo : Real.sqrt ((1 + l) ^ 2 - 4 * l * m) < 1 + l := by
    rw [Real.sqrt_lt hd.le (by positivity)]
    nlinarith
  have hi : Real.sqrt ((1 + l) ^ 2 - 4 * l * m) < l - 1 := by
    rw [Real.sqrt_lt hd.le (by linarith)]
    nlinarith
  have ha : a < turningPoint l :=
    (div_lt_div_iff_of_pos_right pos).mpr (sub_lt_self _ hs)
  have hb : turningPoint l < b :=
    (div_lt_div_iff_of_pos_right pos).mpr (lt_add_of_pos_right _ hs)
  have hb' : b < 1 := by
    unfold b upperRoot
    rw [div_lt_iff₀ pos]
    linarith only [hi]
  have hc : 1 < c := (highSide h (by linarith : 0 ≤ m)).2.mpr hm
  refine ⟨div_pos (sub_pos.mpr lo) pos, ha, hb, hb', hc, ?_, ?_, ?_⟩
  · apply (thermalDeriv (ha.trans (hb.trans hb'))).congr_deriv
    unfold a lowerRoot
    rw [mul_div_cancel₀ _ pos.ne']
    ring
  · apply (thermalDeriv hb').congr_deriv
    unfold b upperRoot
    rw [mul_div_cancel₀ _ pos.ne']
    ring
  · apply (halineDeriv hc).congr_deriv
    unfold c halineRoot
    rw [mul_div_cancel₀ _ pos.ne']
    ring

/-- The reduced Stommel drift at positive parameter and nonnegative forcing has
three distinct nonnegative equilibria exactly above forcing one and below the fold,
with parameter strictly above one. Both boundary forcings are excluded. -/
theorem stommel_three_equilibria_iff {l m : ℝ} (hl : 0 < l) (hm : 0 ≤ m) :
    (∃ x y z : ℝ, 0 ≤ x ∧ x < y ∧ y < z ∧ drift l m x = 0 ∧ drift l m y = 0 ∧
      drift l m z = 0) ↔ 1 < l ∧ 1 < m ∧ m < foldForcing l := by
  constructor
  · rintro ⟨x, y, z, _, hxy, hyz, hx, hy, hz⟩
    have noTwo (u v : ℝ) (cover : ∀ t, drift l m t = 0 → t = u ∨ t = v) : False := by
      rcases cover x hx with rfl | rfl <;> rcases cover y hy with h | h <;>
        rcases cover z hz with g | g <;> linarith
    have h₁ : 1 < m := by
      by_contra! small
      apply noTwo (lowerRoot l m) 1
      intro t ht
      rcases (stommel_equilibria_iff hl hm).mp ht with ⟨_, _, rfl⟩ | ⟨_, h, a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl rfl
      · right
        rw [le_antisymm small a, upperRoot,
          show (1 + l) ^ 2 - 4 * l * 1 = (l - 1) ^ 2 by ring, Real.sqrt_sq (sub_nonneg.mpr h)]
        field_simp
        ring
      · exact Or.inr (le_antisymm (not_lt.mp (mt (highSide hl hm).2.mp small.not_gt))
          ((highSide hl hm).1.mpr a))
    have h₂ : 1 < l := by
      by_contra! small
      apply noTwo (upperRoot l m) (halineRoot l m)
      intro t ht
      rcases (stommel_equilibria_iff hl hm).mp ht with ⟨_, h, _⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩
      · exact (h.elim h₁.not_ge small.not_gt).elim
      · exact Or.inl h
      · exact Or.inr h
    refine ⟨h₂, h₁, ?_⟩
    by_contra! large
    apply noTwo (lowerRoot l m) (halineRoot l m)
    intro t ht
    rcases (stommel_equilibria_iff hl hm).mp ht with ⟨_, _, h⟩ | ⟨h, _, _, rfl⟩ | ⟨_, h⟩
    · exact Or.inl h
    · left
      rw [le_antisymm h large]
      obtain ⟨_, _, _, a, b, _⟩ := stommel_fold_derivatives h₂
      exact b.trans a.symm
    · exact Or.inr h
  · rintro ⟨a, b, c⟩
    obtain ⟨h, h₁, h₂, h₃, h₄, _⟩ := stommel_branch_derivatives a b c
    exact ⟨_, _, _, h.le, h₁.trans h₂, h₃.trans h₄,
      (stommel_equilibria_iff hl hm).mpr (Or.inl ⟨c.le, Or.inr a, rfl⟩),
      (stommel_equilibria_iff hl hm).mpr (Or.inr (Or.inl ⟨c.le, a.le, b.le, rfl⟩)),
      (stommel_equilibria_iff hl hm).mpr (Or.inr (Or.inr ⟨b.le, rfl⟩))⟩

end EarthScience
