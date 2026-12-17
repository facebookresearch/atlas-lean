/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Mechanics.PoinsotRegions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The regular Poinsot components

## i. Overview

Eliminating the axial square from the two conserved levels gives a transverse
ellipse. Its semiaxes are strictly smaller than the sphere radius. Thus the sign
of the axial coordinate selects a continuous lift of the whole ellipse, and the
four-region theorem prevents a connected component from switching lifts.

## ii. Key results

`regular_geometry` gives the compact circle component, the unique intersection
with each transverse ray and an angular parametrization for the regular level.

## iii. References

Derived here from `Mechanics.Poinsot.momentumPolhode`, `Mechanics.Poinsot.encircles`
and `Mechanics.Poinsot.complementary_regions`.
-/

@[expose] public section

namespace Mechanics.Poinsot

open Set
open scoped Matrix

/-- Lift the transverse ellipse `(p cos θ, q sin θ)` to the sphere of radius `r`
on side `s` of axis `i`. The axial square root is positive for `0 < p, q < r`.
Axis `0` uses transverse coordinates two and three, axis `1` coordinates one and two. -/
noncomputable def regularLoop (r p q : ℝ) (i s : Fin 2) (θ : ℝ) : Fin 3 → ℝ :=
  let x := p * Real.cos θ
  let y := q * Real.sin θ
  let w := sign s * Real.sqrt (r ^ 2 - (x ^ 2 + y ^ 2))
  if i = 0 then ![w, x, y] else ![x, y, w]

private def fstIndex (i : Fin 2) : Fin 3 := if i = 0 then 1 else 0
private def sndIndex (i : Fin 2) : Fin 3 := if i = 0 then 2 else 1

private noncomputable def liftPoint (r : ℝ) (i s : Fin 2) (x y : ℝ) : Fin 3 → ℝ :=
  let w := sign s * Real.sqrt (r ^ 2 - (x ^ 2 + y ^ 2))
  if i = 0 then ![w, x, y] else ![x, y, w]

private noncomputable def oval (r p q : ℝ) (i s : Fin 2) (z : Circle) :=
  liftPoint r i s (p * (z : ℂ).re) (q * (z : ℂ).im)

variable {a b c r p q u v d T : ℝ} {i s : Fin 2} {L M J : Fin 3 → ℝ}

private lemma transverse (r : ℝ) (i s : Fin 2) (x y : ℝ) :
    liftPoint r i s x y (fstIndex i) = x ∧ liftPoint r i s x y (sndIndex i) = y ∧
      liftPoint r i s x y (axis i) = sign s * Real.sqrt (r ^ 2 - (x ^ 2 + y ^ 2)) := by
  fin_cases i <;> simp [liftPoint, fstIndex, sndIndex, axis]

private lemma normEq (i : Fin 2) (L : Fin 3 → ℝ) :
    L ⬝ᵥ L = L (axis i) ^ 2 + (L (fstIndex i) ^ 2 + L (sndIndex i) ^ 2) := by
  rw [Matrix.vec3_dotProduct]
  fin_cases i <;> simp only [axis, fstIndex, sndIndex, Fin.zero_eta, Fin.mk_one,
    ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] <;> ring

private lemma signSquare (s : Fin 2) : sign s ^ 2 = 1 := by fin_cases s <;> norm_num [sign]

private lemma recover (sphere : L ∈ momentumSphere r) (side : 0 < sign s * L (axis i)) :
    liftPoint r i s (L (fstIndex i)) (L (sndIndex i)) = L := by
  change L ⬝ᵥ L = r ^ 2 at sphere
  rw [normEq i] at sphere
  have eq : r ^ 2 - (L (fstIndex i) ^ 2 + L (sndIndex i) ^ 2) = (sign s * L (axis i)) ^ 2 := by
    rw [mul_pow, signSquare, one_mul]
    linarith only [sphere]
  have main : sign s * Real.sqrt (r ^ 2 - (L (fstIndex i) ^ 2 + L (sndIndex i) ^ 2)) =
      L (axis i) := by
    rw [eq, Real.sqrt_sq side.le, ← mul_assoc, ← pow_two, signSquare, one_mul]
  unfold liftPoint
  dsimp only
  rw [main]
  funext j
  fin_cases i <;> fin_cases j <;> simp [axis, fstIndex, sndIndex]

private lemma sphereLift {x y : ℝ} (h : x ^ 2 + y ^ 2 < r ^ 2) (i s : Fin 2) :
    liftPoint r i s x y ∈ momentumSphere r ∧ 0 < sign s * liftPoint r i s x y (axis i) := by
  obtain ⟨ex, ey, ew⟩ := transverse r i s x y
  constructor
  · change liftPoint r i s x y ⬝ᵥ liftPoint r i s x y = r ^ 2
    rw [normEq i, ex, ey, ew, mul_pow, signSquare, one_mul, Real.sq_sqrt (sub_nonneg.mpr h.le)]
    ring
  · rw [ew, ← mul_assoc, ← pow_two, signSquare, one_mul]
    exact Real.sqrt_pos.mpr (sub_pos.mpr h)

private lemma realPair (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.sq_norm (z : ℂ)
  rw [Circle.norm_coe, Complex.normSq_apply] at h
  linarith only [h]

private lemma unitPair {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ z : Circle, (z : ℂ).re = x ∧ (z : ℂ).im = y := by
  let w : ℂ := ⟨x, y⟩
  have hw : ‖w‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg w) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    change x * x + y * y = (1 : ℝ) ^ 2
    linarith only [h]
  refine ⟨⟨w, ?_⟩, rfl, rfl⟩
  change w ∈ Metric.sphere (0 : ℂ) 1
  simpa only [Metric.mem_sphere, dist_zero_right] using hw

private lemma ovalContinuous (r p q : ℝ) (i s : Fin 2) : Continuous (oval r p q i s) := by
  apply continuous_pi
  intro j
  unfold oval liftPoint
  by_cases h : i = 0
  · simp only [ite_eq_left h]
    fin_cases j <;> dsimp <;> fun_prop
  · simp only [ite_eq_right h]
    fin_cases j <;> dsimp <;> fun_prop

private lemma ovalInjective (hp : 0 < p) (hq : 0 < q) (r : ℝ) (i s : Fin 2) :
    Function.Injective (oval r p q i s) := by
  intro z w eq
  have hx := congrFun eq (fstIndex i)
  have hy := congrFun eq (sndIndex i)
  unfold oval at hx hy
  rw [(transverse _ _ _ _ _).1, (transverse _ _ _ _ _).1] at hx
  rw [(transverse _ _ _ _ _).2.1, (transverse _ _ _ _ _).2.1] at hy
  exact Circle.ext (Complex.ext (mul_left_cancel₀ hp.ne' hx) (mul_left_cancel₀ hq.ne' hy))

private lemma short {x y : ℝ} (hp : p ^ 2 < r ^ 2) (hq : q ^ 2 < r ^ 2)
    (h : x ^ 2 + y ^ 2 = 1) : (p * x) ^ 2 + (q * y) ^ 2 < r ^ 2 := by
  let m := max (p ^ 2) (q ^ 2)
  have bound : m < r ^ 2 := max_lt hp hq
  calc
    _ ≤ m * x ^ 2 + m * y ^ 2 := by
      rw [mul_pow, mul_pow]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    _ < _ := by rw [← mul_add, h, mul_one]; exact bound

private lemma levelMem : L ∈ momentumPolhode J r T ↔
    L ∈ momentumSphere r ∧ momentumEnergy J L = T := by
  unfold momentumPolhode momentumEnergy energyEllipsoid
  rw [mem_inter_iff, div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm T 2]
  rfl

-- The weights measure the gaps of the reciprocal moments from the selected axis.
private noncomputable def weight (J : Fin 3 → ℝ) (i : Fin 2) (j : Fin 3) :=
  sign i * (1 / J (axis i) - 1 / J j)

private noncomputable def offset (J : Fin 3 → ℝ) (r T : ℝ) (i : Fin 2) :=
  sign i * (r ^ 2 / J (axis i) - 2 * T)

private lemma eliminate (hs : L ∈ momentumSphere r) (J : Fin 3 → ℝ) (i : Fin 2) :
    weight J i (fstIndex i) * L (fstIndex i) ^ 2 +
      weight J i (sndIndex i) * L (sndIndex i) ^ 2 = offset J r (momentumEnergy J L) i := by
  change L ⬝ᵥ L = r ^ 2 at hs
  unfold offset weight momentumEnergy
  rw [← hs, Matrix.vec3_dotProduct, Fin.sum_univ_three]
  fin_cases i <;> norm_num [fstIndex, sndIndex, axis, sign] <;> ring

private lemma levelOval (hs : M ∈ momentumSphere r) (i : Fin 2) :
    M ∈ momentumPolhode J r T ↔
      weight J i (fstIndex i) * M (fstIndex i) ^ 2 +
        weight J i (sndIndex i) * M (sndIndex i) ^ 2 = offset J r T i := by
  rw [levelMem, and_iff_right hs, eliminate hs]
  have ne : sign i ≠ 0 := by fin_cases i <;> norm_num [sign]
  unfold offset
  rw [mul_right_inj' ne]
  constructor <;> intro h <;> linarith

private lemma weightBounds (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (h : L ∈ region ![a, b, c] r i s) :
    let I := ![a, b, c]
    let D := offset I r (momentumEnergy I L) i
    let U := weight I i (fstIndex i)
    let V := weight I i (sndIndex i)
    0 < U ∧ 0 < V ∧ D < r ^ 2 * U ∧ D < r ^ 2 * V := by
  have A := sub_pos.mpr (one_div_lt_one_div_of_lt ha hab)
  have B := sub_pos.mpr (one_div_lt_one_div_of_lt (ha.trans hab) hbc)
  have C := sub_pos.mpr (one_div_lt_one_div_of_lt ha (hab.trans hbc))
  have side := h.2.2
  fin_cases i
  · change r ^ 2 / (2 * b) < momentumEnergy ![a, b, c] L at side
    have d := mul_nonneg (sq_nonneg r) B.le
    norm_num [offset, weight, fstIndex, sndIndex, axis, sign, div_eq_mul_inv] at side d A C ⊢
    exact ⟨by linarith only [A], by linarith only [C], by linarith only [side],
      by linarith only [side, d]⟩
  · change momentumEnergy ![a, b, c] L < r ^ 2 / (2 * b) at side
    have d := mul_nonneg (sq_nonneg r) A.le
    norm_num [offset, weight, fstIndex, sndIndex, axis, sign, div_eq_mul_inv] at side d B C ⊢
    exact ⟨by linarith only [C], by linarith only [B], by linarith only [side, d],
      by linarith only [side]⟩

private lemma offsetPos (hr : 0 < r) (h : L ∈ region J r i s) (hne : L ≠ axisPoint r i s)
    (hu : 0 < weight J i (fstIndex i)) (hv : 0 < weight J i (sndIndex i)) :
    0 < offset J r (momentumEnergy J L) i := by
  rw [← eliminate h.1]
  by_contra! le
  have x : L (fstIndex i) = 0 := by
    by_contra nx
    exact le.not_gt (add_pos_of_pos_of_nonneg (mul_pos hu (sq_pos_of_ne_zero nx))
      (mul_nonneg hv.le (sq_nonneg _)))
  have y : L (sndIndex i) = 0 := by
    by_contra ny
    exact le.not_gt (add_pos_of_nonneg_of_pos (mul_nonneg hu.le (sq_nonneg _))
      (mul_pos hv (sq_pos_of_ne_zero ny)))
  apply hne
  have e := recover h.1 h.2.1
  rw [x, y] at e
  rw [← e]
  funext j
  fin_cases i <;> fin_cases j <;> simp [axisPoint, axis, liftPoint, Real.sqrt_sq hr.le]

private lemma ovalMem (hp : p ^ 2 < r ^ 2) (hq : q ^ 2 < r ^ 2)
    (ep : weight J i (fstIndex i) * p ^ 2 = offset J r T i)
    (eq : weight J i (sndIndex i) * q ^ 2 = offset J r T i) (s : Fin 2) (z : Circle) :
    oval r p q i s z ∈ momentumPolhode J r T ∧ 0 < sign s * oval r p q i s z (axis i) := by
  have h := realPair z
  obtain ⟨sphere, side⟩ := sphereLift (short hp hq h) i s
  refine ⟨(levelOval sphere i).mpr ?_, side⟩
  obtain ⟨ex, ey, _⟩ := transverse r i s (p * (z : ℂ).re) (q * (z : ℂ).im)
  rw [ex, ey, mul_pow, mul_pow, ← mul_assoc, ep, ← mul_assoc, eq, ← mul_add, h, mul_one]

private lemma onOval (hp : 0 < p) (hq : 0 < q) (hd : 0 < offset J r T i)
    (ep : weight J i (fstIndex i) * p ^ 2 = offset J r T i)
    (eq : weight J i (sndIndex i) * q ^ 2 = offset J r T i)
    (hm : M ∈ momentumPolhode J r T) (side : 0 < sign s * M (axis i)) :
    M ∈ range (oval r p q i s) := by
  have e := (levelOval hm.1 i).mp hm
  have unit : (M (fstIndex i) / p) ^ 2 + (M (sndIndex i) / q) ^ 2 = 1 := by
    apply mul_left_cancel₀ hd.ne'
    rw [mul_add, mul_one, div_pow, div_pow]
    calc
      _ = weight J i (fstIndex i) * M (fstIndex i) ^ 2 +
          weight J i (sndIndex i) * M (sndIndex i) ^ 2 := by
        congr 1
        · rw [← ep, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hp.ne')]
        · rw [← eq, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero 2 hq.ne')]
      _ = _ := e
  obtain ⟨z, x, y⟩ := unitPair unit
  refine ⟨z, ?_⟩
  rw [oval, x, y, mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hq.ne']
  exact recover hm.1 side

private lemma ray (hp : 0 < p) (hq : 0 < q) (r : ℝ) (i s : Fin 2)
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃! M : Fin 3 → ℝ, M ∈ range (oval r p q i s) ∧
      ∃ ρ : ℝ, 0 < ρ ∧ M (fstIndex i) = ρ * x ∧ M (sndIndex i) = ρ * y := by
  let D := (x / p) ^ 2 + (y / q) ^ 2
  have hd : 0 < D := by
    by_cases h : x = 0
    · have ny : y ≠ 0 := by intro e; simp [h, e] at hxy
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (div_ne_zero ny hq.ne'))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero h hp.ne')) (sq_nonneg _)
  let ρ := Real.sqrt (1 / D)
  have hr : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have e : ρ ^ 2 * D = 1 := by
    unfold ρ
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hd.ne']
  have pair : (ρ * (x / p)) ^ 2 + (ρ * (y / q)) ^ 2 = 1 := by
    rw [mul_pow, mul_pow, ← mul_add]
    exact e
  obtain ⟨z, zx, zy⟩ := unitPair pair
  have get (w : Circle) (t : ℝ) (hx : oval r p q i s w (fstIndex i) = t * x)
      (hy : oval r p q i s w (sndIndex i) = t * y) :
      (w : ℂ).re = t * (x / p) ∧ (w : ℂ).im = t * (y / q) := by
    unfold oval at hx hy
    rw [(transverse _ _ _ _ _).1] at hx
    rw [(transverse _ _ _ _ _).2.1] at hy
    constructor
    · rw [← mul_div_assoc, eq_div_iff hp.ne', mul_comm]; exact hx
    · rw [← mul_div_assoc, eq_div_iff hq.ne', mul_comm]; exact hy
  refine ⟨oval r p q i s z, ⟨mem_range_self _, ρ, hr, ?_, ?_⟩, ?_⟩
  · rw [oval, (transverse _ _ _ _ _).1, zx, ← mul_div_assoc, mul_div_cancel₀ _ hp.ne']
  · rw [oval, (transverse _ _ _ _ _).2.1, zy, ← mul_div_assoc, mul_div_cancel₀ _ hq.ne']
  · rintro _ ⟨⟨w, rfl⟩, t, ht, hx, hy⟩
    obtain ⟨wx, wy⟩ := get w t hx hy
    have f := realPair w
    rw [wx, wy, mul_pow, mul_pow, ← mul_add] at f
    have same := (sq_eq_sq₀ ht.le hr.le).mp (mul_right_cancel₀ hd.ne' (f.trans e.symm))
    subst t
    exact congrArg (oval r p q i s) (Circle.ext (Complex.ext (wx.trans zx.symm) (wy.trans zy.symm)))

private lemma inSameRegion (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r)
    (h : L ∈ region ![a, b, c] r i s) :
    connectedComponentIn (momentumPolhode ![a, b, c] r (momentumEnergy ![a, b, c] L)) L ⊆
      region ![a, b, c] r i s := by
  let I := ![a, b, c]
  have ne : momentumEnergy I L ≠ r ^ 2 / (2 * b) := by
    have side := h.2.2
    split at side
    · exact side.ne'
    · exact side.ne
  have e := ((complementary_regions ha hab hbc hr).1 i s).2.2.2.2 L h
  rw [← e]
  apply connectedComponentIn_mono
  intro M hM
  exact ⟨hM.1, fun h' => ne ((levelMem.mp hM).2.symm.trans (levelMem.mp h').2)⟩

private lemma ovalRange (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r)
    (h : L ∈ region ![a, b, c] r i s) (hp : 0 < p) (hq : 0 < q)
    (ps : p ^ 2 < r ^ 2) (qs : q ^ 2 < r ^ 2)
    (hd : 0 < offset ![a, b, c] r (momentumEnergy ![a, b, c] L) i)
    (ep : weight ![a, b, c] i (fstIndex i) * p ^ 2 =
      offset ![a, b, c] r (momentumEnergy ![a, b, c] L) i)
    (eq : weight ![a, b, c] i (sndIndex i) * q ^ 2 =
      offset ![a, b, c] r (momentumEnergy ![a, b, c] L) i) :
    range (oval r p q i s) =
      connectedComponentIn (momentumPolhode ![a, b, c] r (momentumEnergy ![a, b, c] L)) L := by
  apply Set.Subset.antisymm
  · apply (isPreconnected_range (ovalContinuous r p q i s)).subset_connectedComponentIn
      (onOval hp hq hd ep eq (levelMem.mpr ⟨h.1, rfl⟩) h.2.1)
    rintro _ ⟨z, rfl⟩
    exact (ovalMem ps qs ep eq s z).1
  · intro M hM
    exact onOval hp hq hd ep eq (connectedComponentIn_subset _ _ hM)
      (inSameRegion ha hab hbc hr h hM).2.1

private lemma loopRange (r p q : ℝ) (i s : Fin 2) :
    range (regularLoop r p q i s) = range (oval r p q i s) := by
  have f : regularLoop r p q i s = oval r p q i s ∘ Circle.exp := by
    funext θ
    simp only [Function.comp_apply, oval, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rfl
  rw [f, Circle.exp_surjective.range_comp]

/-- For strictly ordered positive principal moments `a < b < c` and `r > 0`, the level
component through a point of a complementary region other than its axis point is a
compact circle contained in that region. Its transverse projection meets every open
ray exactly once. It is parametrized by `regularLoop` with positive semiaxes below `r`
whose squared lengths are inversely proportional to the reciprocal-moment gaps from
the selected extreme axis. -/
theorem regular_geometry (ha : 0 < a) (hab : a < b) (hbc : b < c) (hr : 0 < r)
    (h : L ∈ region ![a, b, c] r i s) (hne : L ≠ axisPoint r i s) :
    let I := ![a, b, c]
    let T := momentumEnergy I L
    let C := connectedComponentIn (momentumPolhode I r T) L
    IsCompact C ∧ C ⊆ region I r i s ∧ Nonempty (Circle ≃ₜ C) ∧ encircles I r T L i ∧
    ∃ p q : ℝ, 0 < p ∧ p < r ∧ 0 < q ∧ q < r ∧
      (if i = 0 then 1 / a - 1 / b else 1 / a - 1 / c) * p ^ 2 =
      (if i = 0 then 1 / a - 1 / c else 1 / b - 1 / c) * q ^ 2 ∧
      range (regularLoop r p q i s) = C := by
  intro I T C
  let U := weight I i (fstIndex i)
  let V := weight I i (sndIndex i)
  let D := offset I r T i
  obtain ⟨hu, hv, du, dv⟩ := weightBounds ha hab hbc h
  have hd : 0 < D := offsetPos hr h hne hu hv
  let p := Real.sqrt (D / U)
  let q := Real.sqrt (D / V)
  have hp : 0 < p := Real.sqrt_pos.mpr (div_pos hd hu)
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos hd hv)
  have p2 : p ^ 2 = D / U := Real.sq_sqrt (div_pos hd hu).le
  have q2 : q ^ 2 = D / V := Real.sq_sqrt (div_pos hd hv).le
  have ps : p ^ 2 < r ^ 2 := p2.trans_lt ((div_lt_iff₀ hu).mpr du)
  have qs : q ^ 2 < r ^ 2 := q2.trans_lt ((div_lt_iff₀ hv).mpr dv)
  have ep : U * p ^ 2 = D := by rw [p2, mul_div_cancel₀ _ hu.ne']
  have eq : V * q ^ 2 = D := by rw [q2, mul_div_cancel₀ _ hv.ne']
  have ran : range (oval r p q i s) = C := ovalRange ha hab hbc hr h hp hq ps qs hd ep eq
  have hc := ovalContinuous r p q i s
  have inj := ovalInjective hp hq r i s
  have home : Circle ≃ₜ range (oval r p q i s) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective _ inj)
      (hc.subtype_mk (fun z => mem_range_self z))
  refine ⟨ran ▸ isCompact_range hc, inSameRegion ha hab hbc hr h,
    ⟨home.trans (Homeomorph.setCongr ran)⟩, ?_, p, q, hp, (sq_lt_sq₀ hp.le hr.le).mp ps,
    hq, (sq_lt_sq₀ hq.le hr.le).mp qs, ?_, (loopRange _ _ _ _ _).trans ran⟩
  · intro x y hxy
    have e := ray hp hq r i s x y hxy
    rw [ran] at e
    exact e
  · have e := ep.trans eq.symm
    unfold U V I weight at e
    fin_cases i <;> simpa [fstIndex, sndIndex, axis, sign] using e

end Mechanics.Poinsot
