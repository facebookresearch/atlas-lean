/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lorentzian space

Lorentzian `(n + 1)`-space is `Minkowski n = ℝ × EuclideanSpace ℝ (Fin n)`. Throughout, the
first component `x.1` is the *time* coordinate and `x.2 ∈ ℝⁿ` collects the *space* coordinates.
The Lorentz form is the symmetric bilinear form of signature `(−, +, …, +)`,
```
lorentzForm x y = ⟪x.2, y.2⟫ - x.1 * y.1,
```
given as a `LinearMap.BilinForm`. A vector is *time-like*, *space-like* or *light-like* when its
Lorentz square `lorentzForm x x` is negative, positive or zero; a time-like vector is
*future-pointing* when its time coordinate is positive and *past-pointing* when it is negative.

We prove that the future (and past) time-like cone is open, convex and connected, that a nonzero
vector Lorentz-orthogonal to a time-like vector is space-like, that the Lorentz form satisfies the
Cauchy–Schwarz inequality on the Lorentz-orthogonal complement of a time-like vector, and the
*reverse* Cauchy–Schwarz inequality for time-like vectors: for future-pointing `x, y`,
```
lorentzForm x y ≤ - timeNorm x * timeNorm y,   timeNorm x = √(- lorentzForm x x),
```
with equality exactly when `y` is a multiple of `x`. This gives the time-like angle
`arcosh (- lorentzForm x y / (timeNorm x * timeNorm y))` between future-pointing vectors.

## Main declarations

* `MathlibExt.Hyperbolic.Minkowski n`, `MathlibExt.Hyperbolic.lorentzForm`: Lorentzian space and
  its Lorentz form; `lorentzForm_apply`, `lorentzForm_comm`, `lorentzForm_isSymm`.
* `IsTimelike`, `IsSpacelike`, `IsLightlike`, `IsFutureTimelike`, `IsPastTimelike`: causal
  character; `isFutureTimelike_iff` (`‖x.2‖ < x.1`).
* `isOpen_setOf_isFutureTimelike`, `convex_setOf_isFutureTimelike`,
  `isConnected_setOf_isFutureTimelike` and their past versions.
* `IsTimelike.isSpacelike_of_orthogonal`, `IsTimelike.abs_lorentzForm_le_of_orthogonal`:
  the orthogonal complement of a time-like vector is space-like, with a Cauchy–Schwarz inequality.
* `IsTimelike.lorentzForm_sq_le`, `IsTimelike.lorentzForm_sq_eq_iff`: reverse Cauchy–Schwarz in
  squared form and its equality case; `IsFutureTimelike.lorentzForm_le` and
  `IsFutureTimelike.lorentzForm_eq_iff`: the signed form for future-pointing time-like vectors;
  `IsTimelike.timeNorm_mul_timeNorm_le_abs`: `timeNorm x * timeNorm y ≤ |⟪x, y⟫_L|` for any two
  time-like vectors.
* `timeAngle`, `IsFutureTimelike.lorentzForm_eq_neg_mul_cosh_timeAngle`,
  `IsFutureTimelike.timeAngle_eq_zero_iff`.
* `lorentzForm_map_iff`: a linear map preserves the Lorentz form iff it preserves Lorentz squares.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Chapter 3.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

noncomputable section

open Real

namespace MathlibExt.Hyperbolic

/-- **Lorentzian space.** `Minkowski n = ℝ × ℝⁿ`, Lorentzian `(n + 1)`-space, whose first
component is the time coordinate and whose second component collects the `n` space coordinates.
As a type it is the product of `ℝ` and `EuclideanSpace ℝ (Fin n)`, with the product topology; its
Lorentz form is `lorentzForm`. -/
abbrev Minkowski (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- **The Lorentz form.** The symmetric bilinear form `⟪x.2, y.2⟫ - x.1 * y.1` of signature
`(−, +, …, +)` on Lorentzian space `ℝ × ℝⁿ`, where the first coordinate is time. -/
def lorentzForm {n : ℕ} : LinearMap.BilinForm ℝ (Minkowski n) :=
  LinearMap.mk₂ ℝ (fun x y => inner ℝ x.2 y.2 - x.1 * y.1)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_left, smul_eq_mul,
      RCLike.conj_to_real]; ring)
    (fun x y z => by simp only [Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, inner_smul_right, smul_eq_mul]; ring)

theorem lorentzForm_apply (x y : Minkowski n) :
    lorentzForm x y = inner ℝ x.2 y.2 - x.1 * y.1 := rfl

/-- The Lorentz form is symmetric. -/
theorem lorentzForm_comm (x y : Minkowski n) : lorentzForm x y = lorentzForm y x := by
  rw [lorentzForm_apply, lorentzForm_apply, real_inner_comm, mul_comm]

theorem lorentzForm_isSymm : (lorentzForm : LinearMap.BilinForm ℝ (Minkowski n)).IsSymm :=
  ⟨fun x y => lorentzForm_comm x y⟩

/-- The Lorentz form in coordinates: `lorentzForm x y = -(x.1 * y.1) + Σ i, x.2 i * y.2 i`. -/
theorem lorentzForm_eq_sum (x y : Minkowski n) :
    lorentzForm x y = -(x.1 * y.1) + ∑ i : Fin n, x.2 i * y.2 i := by
  simp [lorentzForm_apply, PiLp.inner_apply, mul_comm]
  ring

/-- The Lorentz square of a vector is the square of the Euclidean norm of its space part minus the
square of its time coordinate. -/
theorem lorentzForm_self (x : Minkowski n) : lorentzForm x x = ‖x.2‖ ^ 2 - x.1 ^ 2 := by
  simp [lorentzForm_apply, pow_two]

/-- Expansion of the Lorentz square of `x + t • y`. -/
theorem lorentzForm_add_smul_self (x y : Minkowski n) (t : ℝ) :
    lorentzForm (x + t • y) (x + t • y) =
      lorentzForm x x + 2 * t * lorentzForm x y + t ^ 2 * lorentzForm y y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    lorentzForm_comm y x]
  ring

theorem finrank_minkowski (n : ℕ) : Module.finrank ℝ (Minkowski n) = n + 1 := by
  simp [Module.finrank_prod, Nat.add_comm]

/-! ### Causal character -/

/-- A vector of Lorentzian space is time-like if its Lorentz square is negative. -/
def IsTimelike (x : Minkowski n) : Prop := lorentzForm x x < 0

/-- A vector of Lorentzian space is space-like if its Lorentz square is positive. -/
def IsSpacelike (x : Minkowski n) : Prop := 0 < lorentzForm x x

/-- A vector of Lorentzian space is light-like if its Lorentz square is zero (this includes the
zero vector). -/
def IsLightlike (x : Minkowski n) : Prop := lorentzForm x x = 0

/-- A vector of Lorentzian space is future-pointing time-like if it is time-like and its time
coordinate (the first coordinate) is positive. -/
def IsFutureTimelike (x : Minkowski n) : Prop := IsTimelike x ∧ 0 < x.1

/-- A vector of Lorentzian space is past-pointing time-like if it is time-like and its time
coordinate (the first coordinate) is negative. -/
def IsPastTimelike (x : Minkowski n) : Prop := IsTimelike x ∧ x.1 < 0

theorem isLightlike_iff (x : Minkowski n) : IsLightlike x ↔ x.1 ^ 2 = ‖x.2‖ ^ 2 := by
  rw [IsLightlike, lorentzForm_self]
  constructor <;> intro h <;> linarith

/-- A vector is future-pointing time-like iff its time coordinate exceeds the Euclidean norm of its
space part. -/
theorem isFutureTimelike_iff (x : Minkowski n) : IsFutureTimelike x ↔ ‖x.2‖ < x.1 := by
  rw [IsFutureTimelike, IsTimelike, lorentzForm_self]
  have hn := norm_nonneg x.2
  constructor
  · rintro ⟨h, ht⟩
    nlinarith
  · intro h
    constructor <;> nlinarith

/-- A vector is past-pointing time-like iff minus its time coordinate exceeds the Euclidean norm of
its space part. -/
theorem isPastTimelike_iff (x : Minkowski n) : IsPastTimelike x ↔ ‖x.2‖ < -x.1 := by
  rw [IsPastTimelike, IsTimelike, lorentzForm_self]
  have hn := norm_nonneg x.2
  constructor
  · rintro ⟨h, ht⟩
    nlinarith
  · intro h
    constructor <;> nlinarith

theorem isFutureTimelike_neg_iff (x : Minkowski n) : IsFutureTimelike (-x) ↔ IsPastTimelike x := by
  simp [isFutureTimelike_iff, isPastTimelike_iff]

theorem IsFutureTimelike.smul {x : Minkowski n} (hx : IsFutureTimelike x) {t : ℝ} (ht : 0 < t) :
    IsFutureTimelike (t • x) := by
  rw [isFutureTimelike_iff] at hx ⊢
  simpa [norm_smul, Real.norm_eq_abs, abs_of_pos ht] using mul_lt_mul_of_pos_left hx ht

theorem IsFutureTimelike.add {x y : Minkowski n} (hx : IsFutureTimelike x)
    (hy : IsFutureTimelike y) : IsFutureTimelike (x + y) := by
  rw [isFutureTimelike_iff] at hx hy ⊢
  exact lt_of_le_of_lt (norm_add_le x.2 y.2) (add_lt_add hx hy)

theorem IsPastTimelike.smul {x : Minkowski n} (hx : IsPastTimelike x) {t : ℝ} (ht : 0 < t) :
    IsPastTimelike (t • x) := by
  rw [← isFutureTimelike_neg_iff] at hx ⊢
  simpa using hx.smul ht

theorem IsPastTimelike.add {x y : Minkowski n} (hx : IsPastTimelike x) (hy : IsPastTimelike y) :
    IsPastTimelike (x + y) := by
  rw [← isFutureTimelike_neg_iff] at hx hy ⊢
  simpa [neg_add, add_comm] using hx.add hy

/-- The time coordinate of a time-like vector is nonzero. -/
theorem IsTimelike.fst_ne_zero {x : Minkowski n} (hx : IsTimelike x) : x.1 ≠ 0 := by
  intro ht
  have h : ‖x.2‖ ^ 2 - x.1 ^ 2 < 0 := by rw [IsTimelike, lorentzForm_self] at hx; exact hx
  rw [ht] at h
  nlinarith [sq_nonneg ‖x.2‖]

/-- A time-like vector is future-pointing or past-pointing. -/
theorem IsTimelike.isFutureTimelike_or_isPastTimelike {x : Minkowski n} (hx : IsTimelike x) :
    IsFutureTimelike x ∨ IsPastTimelike x := by
  rcases lt_or_gt_of_ne hx.fst_ne_zero with h | h
  · exact Or.inr ⟨hx, h⟩
  · exact Or.inl ⟨hx, h⟩

/-! ### Topology of the time-like cones -/

/-- The future time-like cone is open. -/
theorem isOpen_setOf_isFutureTimelike (n : ℕ) :
    IsOpen {x : Minkowski n | IsFutureTimelike x} := by
  simp only [isFutureTimelike_iff]
  exact isOpen_lt continuous_snd.norm continuous_fst

/-- The past time-like cone is open. -/
theorem isOpen_setOf_isPastTimelike (n : ℕ) : IsOpen {x : Minkowski n | IsPastTimelike x} := by
  simp only [isPastTimelike_iff]
  exact isOpen_lt continuous_snd.norm continuous_fst.neg

/-- The future time-like cone is convex. -/
theorem convex_setOf_isFutureTimelike (n : ℕ) :
    Convex ℝ {x : Minkowski n | IsFutureTimelike x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, isFutureTimelike_iff] at hx hy ⊢
  have hstrict : a * ‖x.2‖ + b * ‖y.2‖ < a * x.1 + b * y.1 := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_mul, zero_add] at hab ⊢
      subst b
      simpa using hy
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
        (mul_le_mul_of_nonneg_left hy.le hb)
  exact lt_of_le_of_lt (by
    simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      using norm_add_le (a • x.2) (b • y.2)) hstrict

/-- The past time-like cone is convex. -/
theorem convex_setOf_isPastTimelike (n : ℕ) : Convex ℝ {x : Minkowski n | IsPastTimelike x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, ← isFutureTimelike_neg_iff] at hx hy ⊢
  have h := convex_setOf_isFutureTimelike n hx hy ha hb hab
  simpa [smul_neg, neg_add, add_comm] using h

/-- The future time-like cone is connected. -/
theorem isConnected_setOf_isFutureTimelike (n : ℕ) :
    IsConnected {x : Minkowski n | IsFutureTimelike x} :=
  (convex_setOf_isFutureTimelike n).isConnected ⟨(1, 0), by simp [isFutureTimelike_iff]⟩

/-- The past time-like cone is connected. -/
theorem isConnected_setOf_isPastTimelike (n : ℕ) :
    IsConnected {x : Minkowski n | IsPastTimelike x} :=
  (convex_setOf_isPastTimelike n).isConnected ⟨(-1, 0), by simp [isPastTimelike_iff]⟩

/-! ### Orthogonal complements of time-like vectors -/

/-- A nonzero vector Lorentz-orthogonal to a time-like vector is space-like. -/
theorem IsTimelike.isSpacelike_of_orthogonal {x y : Minkowski n} (hx : IsTimelike x)
    (hy : y ≠ 0) (hxy : lorentzForm x y = 0) : IsSpacelike y := by
  have hxq : ‖x.2‖ ^ 2 < x.1 ^ 2 := by
    rw [IsTimelike, lorentzForm_self] at hx
    linarith
  have ho : inner ℝ x.2 y.2 = x.1 * y.1 := by
    simpa [lorentzForm_apply, sub_eq_zero] using hxy
  have hc : (x.1 * y.1) ^ 2 ≤ ‖x.2‖ ^ 2 * ‖y.2‖ ^ 2 := by
    rw [← ho]
    calc (inner ℝ x.2 y.2) ^ 2 = |inner ℝ x.2 y.2| ^ 2 := (sq_abs _).symm
      _ ≤ (‖x.2‖ * ‖y.2‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖x.2‖ ^ 2 * ‖y.2‖ ^ 2 := by ring
  have hs : 0 < ‖y.2‖ ^ 2 := by
    by_contra h
    have hz : y.2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖y.2‖])
    have htime : y.1 = 0 := by
      rw [hz, inner_zero_right] at ho
      rcases mul_eq_zero.mp ho.symm with h | h
      · nlinarith
      · exact h
    exact hy (Prod.ext htime hz)
  have hg : 0 < (x.1 ^ 2 - ‖x.2‖ ^ 2) * ‖y.2‖ ^ 2 := mul_pos (sub_pos.mpr hxq) hs
  rw [IsSpacelike, lorentzForm_self]
  nlinarith

/-- The Lorentz square is nonnegative on the Lorentz-orthogonal complement of a time-like
vector. -/
theorem IsTimelike.lorentzForm_self_nonneg_of_orthogonal {x y : Minkowski n} (hx : IsTimelike x)
    (hxy : lorentzForm x y = 0) : 0 ≤ lorentzForm y y := by
  by_cases hy : y = 0
  · simp [hy]
  · exact (hx.isSpacelike_of_orthogonal hy hxy).le

/-- On the Lorentz-orthogonal complement of a time-like vector, only the zero vector has Lorentz
square zero. -/
theorem IsTimelike.eq_zero_of_orthogonal {x y : Minkowski n} (hx : IsTimelike x)
    (hxy : lorentzForm x y = 0) (hy : lorentzForm y y = 0) : y = 0 := by
  by_contra h
  have hp := hx.isSpacelike_of_orthogonal h hxy
  rw [IsSpacelike] at hp
  linarith

/-- Lorentz-orthogonal projection away from a vector `x` with `⟪x, x⟫_L ≠ 0`: the vector
`p = y + (-⟪x, y⟫_L / ⟪x, x⟫_L) • x` is Lorentz orthogonal to `x`, and
`⟪p, p⟫_L ⟪x, x⟫_L = ⟪x, x⟫_L ⟪y, y⟫_L - ⟪x, y⟫_L ^ 2`. -/
private theorem lorentzForm_proj {x : Minkowski n} (y : Minkowski n) (hx : lorentzForm x x ≠ 0) :
    lorentzForm x (y + (-lorentzForm x y / lorentzForm x x) • x) = 0 ∧
      lorentzForm (y + (-lorentzForm x y / lorentzForm x x) • x)
          (y + (-lorentzForm x y / lorentzForm x x) • x) * lorentzForm x x =
        lorentzForm x x * lorentzForm y y - lorentzForm x y ^ 2 := by
  constructor
  · simp only [map_add, map_smul, smul_eq_mul]
    field_simp
    ring
  · rw [lorentzForm_add_smul_self, lorentzForm_comm y x]
    field_simp
    ring

/-- **Cauchy–Schwarz on the orthogonal complement of a time-like vector**, squared form. -/
theorem IsTimelike.lorentzForm_sq_le_of_orthogonal {x u v : Minkowski n} (hx : IsTimelike x)
    (hu : lorentzForm x u = 0) (hv : lorentzForm x v = 0) :
    lorentzForm u v ^ 2 ≤ lorentzForm u u * lorentzForm v v := by
  by_cases hz : v = 0
  · simp [hz]
  have hp : 0 < lorentzForm v v := hx.isSpacelike_of_orthogonal hz hv
  have ho : lorentzForm x (u + (-lorentzForm v u / lorentzForm v v) • v) = 0 := by
    rw [map_add, map_smul, hu, hv, smul_zero, add_zero]
  have hn := hx.lorentzForm_self_nonneg_of_orthogonal ho
  have h := mul_nonneg hn hp.le
  rw [(lorentzForm_proj u hp.ne').2, lorentzForm_comm v u] at h
  linarith

/-- **Cauchy–Schwarz on the orthogonal complement of a time-like vector**: for `u, v` Lorentz
orthogonal to a time-like vector `x`, `|⟪u, v⟫_L| ≤ √⟪u, u⟫_L · √⟪v, v⟫_L`. -/
theorem IsTimelike.abs_lorentzForm_le_of_orthogonal {x u v : Minkowski n} (hx : IsTimelike x)
    (hu : lorentzForm x u = 0) (hv : lorentzForm x v = 0) :
    |lorentzForm u v| ≤ √(lorentzForm u u) * √(lorentzForm v v) := by
  have hsq := hx.lorentzForm_sq_le_of_orthogonal hu hv
  have hsu := Real.sq_sqrt (hx.lorentzForm_self_nonneg_of_orthogonal hu)
  have hsv := Real.sq_sqrt (hx.lorentzForm_self_nonneg_of_orthogonal hv)
  have hp : (√(lorentzForm u u) * √(lorentzForm v v)) ^ 2 =
      lorentzForm u u * lorentzForm v v := by rw [mul_pow, hsu, hsv]
  have hn := mul_nonneg (Real.sqrt_nonneg (lorentzForm u u)) (Real.sqrt_nonneg (lorentzForm v v))
  nlinarith [sq_abs (lorentzForm u v)]

/-! ### Reverse Cauchy–Schwarz -/

/-- Two future-pointing time-like vectors have negative Lorentz product. -/
theorem IsFutureTimelike.lorentzForm_neg {x y : Minkowski n} (hx : IsFutureTimelike x)
    (hy : IsFutureTimelike y) : lorentzForm x y < 0 := by
  have hnx := (isFutureTimelike_iff x).mp hx
  have hny := (isFutureTimelike_iff y).mp hy
  have hp : ‖x.2‖ * ‖y.2‖ < x.1 * y.1 :=
    calc ‖x.2‖ * ‖y.2‖ ≤ x.1 * ‖y.2‖ := mul_le_mul_of_nonneg_right hnx.le (norm_nonneg _)
      _ < x.1 * y.1 := mul_lt_mul_of_pos_left hny hx.2
  have hc := real_inner_le_norm x.2 y.2
  rw [lorentzForm_apply]
  linarith

/-- A time-like vector whose Lorentz product with a future-pointing time-like vector is negative
is itself future-pointing. -/
theorem IsFutureTimelike.isFutureTimelike_of_lorentzForm_neg {x y : Minkowski n}
    (hx : IsFutureTimelike x) (hy : IsTimelike y) (hxy : lorentzForm x y < 0) :
    IsFutureTimelike y := by
  rcases hy.isFutureTimelike_or_isPastTimelike with h | h
  · exact h
  · have hn := hx.lorentzForm_neg ((isFutureTimelike_neg_iff y).mpr h)
    rw [map_neg] at hn
    linarith

/-- **Reverse Cauchy–Schwarz inequality**, squared form: if `x` is time-like, then for every `y`,
`⟪x, x⟫_L ⟪y, y⟫_L ≤ ⟪x, y⟫_L ^ 2`. -/
theorem IsTimelike.lorentzForm_sq_le {x : Minkowski n} (hx : IsTimelike x) (y : Minkowski n) :
    lorentzForm x x * lorentzForm y y ≤ lorentzForm x y ^ 2 := by
  have hq : lorentzForm x x ≠ 0 := ne_of_lt hx
  obtain ⟨ho, he⟩ := lorentzForm_proj y hq
  have hn := hx.lorentzForm_self_nonneg_of_orthogonal ho
  have hm := mul_nonpos_of_nonneg_of_nonpos hn hx.le
  rw [he] at hm
  linarith

/-- Equality case of the squared reverse Cauchy–Schwarz inequality: for time-like `x`,
`⟪x, x⟫_L ⟪y, y⟫_L = ⟪x, y⟫_L ^ 2` iff `y` is a scalar multiple of `x`. -/
theorem IsTimelike.lorentzForm_sq_eq_iff {x : Minkowski n} (hx : IsTimelike x) (y : Minkowski n) :
    lorentzForm x x * lorentzForm y y = lorentzForm x y ^ 2 ↔ ∃ t : ℝ, y = t • x := by
  have hq : lorentzForm x x ≠ 0 := ne_of_lt hx
  constructor
  · intro heq
    obtain ⟨ho, he⟩ := lorentzForm_proj y hq
    set t : ℝ := -lorentzForm x y / lorentzForm x x
    rw [heq, sub_self] at he
    have hz := hx.eq_zero_of_orthogonal ho ((mul_eq_zero.mp he).resolve_right hq)
    refine ⟨-t, ?_⟩
    simpa [neg_smul] using eq_neg_of_add_eq_zero_left hz
  · rintro ⟨t, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- The time-norm `√(-⟪x, x⟫_L)` of a vector of Lorentzian space; for a time-like vector it is the
positive real number whose square is minus the Lorentz square. -/
def timeNorm (x : Minkowski n) : ℝ := √(-lorentzForm x x)

theorem IsTimelike.timeNorm_sq {x : Minkowski n} (hx : IsTimelike x) :
    timeNorm x ^ 2 = -lorentzForm x x :=
  Real.sq_sqrt (neg_nonneg.mpr hx.le)

theorem IsTimelike.timeNorm_pos {x : Minkowski n} (hx : IsTimelike x) : 0 < timeNorm x :=
  Real.sqrt_pos.mpr (neg_pos.mpr hx)

private theorem timeNorm_mul_sq {x y : Minkowski n} (hx : IsTimelike x) (hy : IsTimelike y) :
    (timeNorm x * timeNorm y) ^ 2 = lorentzForm x x * lorentzForm y y := by
  rw [mul_pow, hx.timeNorm_sq, hy.timeNorm_sq]
  ring

/-- **Reverse Cauchy–Schwarz inequality.** For future-pointing time-like vectors `x, y`,
`⟪x, y⟫_L ≤ -timeNorm x * timeNorm y`. -/
theorem IsFutureTimelike.lorentzForm_le {x y : Minkowski n} (hx : IsFutureTimelike x)
    (hy : IsFutureTimelike y) : lorentzForm x y ≤ -timeNorm x * timeNorm y := by
  have hs := hx.1.lorentzForm_sq_le y
  have hn := hx.lorentzForm_neg hy
  have hm := timeNorm_mul_sq hx.1 hy.1
  have hp : 0 ≤ timeNorm x * timeNorm y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

/-- Equality case of the reverse Cauchy–Schwarz inequality, for time-like `x, y` with
`⟪x, y⟫_L ≤ -timeNorm x * timeNorm y`: equality holds iff `y` is a scalar multiple of `x`. -/
private theorem IsTimelike.lorentzForm_eq_iff_of_le {x y : Minkowski n} (hx : IsTimelike x)
    (hy : IsTimelike y) (hxy : lorentzForm x y ≤ -timeNorm x * timeNorm y) :
    lorentzForm x y = -timeNorm x * timeNorm y ↔ ∃ t : ℝ, y = t • x := by
  have hs := timeNorm_mul_sq hx hy
  have hp : 0 ≤ timeNorm x * timeNorm y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← hx.lorentzForm_sq_eq_iff y]
  constructor <;> intro h <;> nlinarith

/-- Equality case of the reverse Cauchy–Schwarz inequality: for future-pointing time-like `x, y`,
`⟪x, y⟫_L = -timeNorm x * timeNorm y` iff `y` is a scalar multiple of `x`. -/
theorem IsFutureTimelike.lorentzForm_eq_iff {x y : Minkowski n} (hx : IsFutureTimelike x)
    (hy : IsFutureTimelike y) :
    lorentzForm x y = -timeNorm x * timeNorm y ↔ ∃ t : ℝ, y = t • x :=
  hx.1.lorentzForm_eq_iff_of_le hy.1 (hx.lorentzForm_le hy)

private theorem lorentzForm_neg_neg (u v : Minkowski n) :
    lorentzForm (-u) (-v) = lorentzForm u v := by
  rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]

/-- **Reverse Cauchy–Schwarz inequality** for past-pointing time-like vectors. -/
theorem IsPastTimelike.lorentzForm_le {x y : Minkowski n} (hx : IsPastTimelike x)
    (hy : IsPastTimelike y) : lorentzForm x y ≤ -timeNorm x * timeNorm y := by
  have h := ((isFutureTimelike_neg_iff x).mpr hx).lorentzForm_le
    ((isFutureTimelike_neg_iff y).mpr hy)
  have hmod (v : Minkowski n) : timeNorm (-v) = timeNorm v := by
    simp only [timeNorm, lorentzForm_neg_neg]
  simpa only [lorentzForm_neg_neg, hmod] using h

/-- Equality case of the reverse Cauchy–Schwarz inequality for past-pointing time-like vectors. -/
theorem IsPastTimelike.lorentzForm_eq_iff {x y : Minkowski n} (hx : IsPastTimelike x)
    (hy : IsPastTimelike y) :
    lorentzForm x y = -timeNorm x * timeNorm y ↔ ∃ t : ℝ, y = t • x :=
  hx.1.lorentzForm_eq_iff_of_le hy.1 (hx.lorentzForm_le hy)

/-- **Reverse Cauchy–Schwarz inequality** for any two time-like vectors, on the same sheet or
not: `timeNorm x * timeNorm y ≤ |⟪x, y⟫_L|`. -/
theorem IsTimelike.timeNorm_mul_timeNorm_le_abs {x y : Minkowski n} (hx : IsTimelike x)
    (hy : IsTimelike y) : timeNorm x * timeNorm y ≤ |lorentzForm x y| := by
  have hs := hx.lorentzForm_sq_le y
  have hm := timeNorm_mul_sq hx hy
  have hp : 0 ≤ timeNorm x * timeNorm y := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have ha := abs_nonneg (lorentzForm x y)
  have hsa := sq_abs (lorentzForm x y)
  nlinarith

/-! ### Time-like angles -/

/-- The time-like angle `arcosh (-⟪x, y⟫_L / (timeNorm x * timeNorm y))` between two vectors of
Lorentzian space. It is meaningful for two future-pointing (or two past-pointing) time-like vectors;
for vectors on different sheets the argument is at most `-1`, outside the domain of `arcosh`, and
the value has no geometric meaning. -/
def timeAngle (x y : Minkowski n) : ℝ :=
  Real.arcosh (-lorentzForm x y / (timeNorm x * timeNorm y))

theorem IsFutureTimelike.one_le_timeAngle_arg {x y : Minkowski n} (hx : IsFutureTimelike x)
    (hy : IsFutureTimelike y) : 1 ≤ -lorentzForm x y / (timeNorm x * timeNorm y) := by
  have hp := mul_pos hx.1.timeNorm_pos hy.1.timeNorm_pos
  rw [le_div_iff₀ hp]
  have h := hx.lorentzForm_le hy
  nlinarith

theorem IsFutureTimelike.timeAngle_nonneg {x y : Minkowski n} (hx : IsFutureTimelike x)
    (hy : IsFutureTimelike y) : 0 ≤ timeAngle x y :=
  Real.arcosh_nonneg (hx.one_le_timeAngle_arg hy)

/-- For future-pointing time-like `x, y`, `⟪x, y⟫_L = -timeNorm x · timeNorm y · cosh η`, where
`η = timeAngle x y`. -/
theorem IsFutureTimelike.lorentzForm_eq_neg_mul_cosh_timeAngle {x y : Minkowski n}
    (hx : IsFutureTimelike x) (hy : IsFutureTimelike y) :
    lorentzForm x y = -(timeNorm x * timeNorm y) * Real.cosh (timeAngle x y) := by
  rw [timeAngle, Real.cosh_arcosh (hx.one_le_timeAngle_arg hy)]
  have hp := ne_of_gt (mul_pos hx.1.timeNorm_pos hy.1.timeNorm_pos)
  field_simp
  rw [eq_div_iff hp]
  ring

/-- The time-like angle between future-pointing time-like vectors `x, y` vanishes iff `y` is a
positive multiple of `x`. -/
theorem IsFutureTimelike.timeAngle_eq_zero_iff {x y : Minkowski n} (hx : IsFutureTimelike x)
    (hy : IsFutureTimelike y) : timeAngle x y = 0 ↔ ∃ t : ℝ, 0 < t ∧ y = t • x := by
  have hp := ne_of_gt (mul_pos hx.1.timeNorm_pos hy.1.timeNorm_pos)
  rw [timeAngle, Real.arcosh_eq_zero_iff (hx.one_le_timeAngle_arg hy), div_eq_one_iff_eq hp]
  constructor
  · intro he
    obtain ⟨t, ht⟩ := (hx.lorentzForm_eq_iff hy).mp (by linarith)
    refine ⟨t, ?_, ht⟩
    have hpos := hy.2
    rw [ht, Prod.smul_fst, smul_eq_mul] at hpos
    by_contra h
    nlinarith [hx.2, not_lt.mp h]
  · rintro ⟨t, _, ht⟩
    have he := (hx.lorentzForm_eq_iff hy).mpr ⟨t, ht⟩
    linarith

/-! ### Linear maps preserving the Lorentz form -/

/-- A linear map of Lorentzian space preserves the Lorentz form iff it preserves Lorentz squares
(polarisation, `LinearMap.isOrthogonal_of_forall_apply_same`). -/
theorem lorentzForm_map_iff (L : Minkowski n →ₗ[ℝ] Minkowski n) :
    (∀ x y, lorentzForm (L x) (L y) = lorentzForm x y) ↔
      ∀ x, lorentzForm (L x) (L x) = lorentzForm x x :=
  ⟨fun h x => h x x, fun h => LinearMap.isOrthogonal_of_forall_apply_same L
    (mul_right_injective₀ two_ne_zero) ⟨fun x y => lorentzForm_comm x y⟩ h⟩

end MathlibExt.Hyperbolic
