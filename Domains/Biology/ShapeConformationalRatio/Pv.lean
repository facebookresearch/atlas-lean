/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib

/-! # Fixed-point enclosures of nonnegative reals

A `Pv` is a pair of natural numbers `(lo, hi)` standing for the interval
`[lo / 2^80, hi / 2^80]`.  All operations round outwards and use only `Nat` arithmetic, which
the kernel evaluates quickly.
-/

@[expose] public section

namespace Domains.Biology.ShapeConformationalRatio.Num

/- The fixed-point scale. -/
def Sc : ℕ := 2 ^ 96

theorem Sc_pos : 0 < Sc := by unfold Sc; positivity

/- A fixed-point interval of nonnegative reals. -/
structure Pv where
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

/- Membership of a real in an enclosure. -/
def Pv.Mem (x : ℝ) (a : Pv) : Prop := (a.lo : ℝ) / Sc ≤ x ∧ x ≤ (a.hi : ℝ) / Sc

/- Ceiling division. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem cdiv_spec {a b : ℕ} (hb : 0 < b) :
    a ≤ cdiv a b * b ∧ cdiv a b * b < a + b := by
  unfold cdiv
  have hm : (a + b - 1) + 1 = a + b := by omega
  have h2 := Nat.div_add_mod (a + b - 1) b
  have h3 := Nat.mod_lt (a + b - 1) hb
  generalize (a + b - 1) / b = q at *
  generalize (a + b - 1) % b = r at *
  generalize a + b - 1 = m at *
  have hc := mul_comm q b
  constructor <;> nlinarith

theorem cdiv_ge {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℝ) := by
  have h := (cdiv_spec (a := a) hb).1
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast h

theorem cdiv_le {a b : ℕ} (hb : 0 < b) : (cdiv a b : ℝ) ≤ (a : ℝ) / b + 1 := by
  have h := (cdiv_spec (a := a) hb).2
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : (cdiv a b : ℝ) * b < a + b := by exact_mod_cast h
  rw [div_add_one hb'.ne', le_div_iff₀ hb']
  linarith

theorem div_ge {a b : ℕ} (hb : 0 < b) : (a / b : ℕ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b


namespace Pv

def zero : Pv := ⟨0, 0⟩
def one : Pv := ⟨Sc, Sc⟩
def ofNat (n : ℕ) : Pv := ⟨n * Sc, n * Sc⟩

def add (a b : Pv) : Pv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def mul (a b : Pv) : Pv := ⟨a.lo * b.lo / Sc, cdiv (a.hi * b.hi) Sc⟩
def mulNat (a : Pv) (n : ℕ) : Pv := ⟨a.lo * n, a.hi * n⟩
def divNat (a : Pv) (n : ℕ) : Pv := ⟨a.lo / n, cdiv a.hi n⟩
def div (a b : Pv) : Pv := ⟨a.lo * Sc / b.hi, cdiv (a.hi * Sc) b.lo⟩
def sub (a b : Pv) : Pv := ⟨a.lo - b.hi, a.hi - b.lo⟩
/- Division by the square of `c / Sc`, without intermediate rounding. -/
def divSq (a : Pv) (c : ℕ) : Pv := ⟨a.lo * Sc * Sc / (c * c), cdiv (a.hi * Sc * Sc) (c * c)⟩
/- The enclosure of the rational `n / d`. -/
def const (n d : ℕ) : Pv := ⟨n * Sc / d, cdiv (n * Sc) d⟩
/- The convex hull. -/
def hull (a b : Pv) : Pv := ⟨min a.lo b.lo, max a.hi b.hi⟩

variable {x y : ℝ} {a b : Pv}

theorem Mem.nonneg (h : Pv.Mem x a) : 0 ≤ x :=
  le_trans (by positivity) h.1

theorem Mem.lo_le_hi (h : Pv.Mem x a) : (a.lo : ℝ) ≤ a.hi := by
  have := le_trans h.1 h.2
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  rwa [div_le_div_iff_of_pos_right hS] at this

theorem mem_add (hx : Pv.Mem x a) (hy : Pv.Mem y b) : Pv.Mem (x + y) (add a b) := by
  unfold Pv.Mem add at *
  push_cast
  constructor
  · rw [add_div]; linarith [hx.1, hy.1]
  · rw [add_div]; linarith [hx.2, hy.2]

theorem mem_mul (hx : Pv.Mem x a) (hy : Pv.Mem y b) : Pv.Mem (x * y) (mul a b) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hx0 := hx.nonneg
  have hy0 := hy.nonneg
  unfold Pv.Mem mul at *
  constructor
  · calc ((a.lo * b.lo / Sc : ℕ) : ℝ) / Sc ≤ ((a.lo * b.lo : ℕ) : ℝ) / Sc / Sc := by
          gcongr; exact div_ge Sc_pos
      _ = (a.lo / Sc) * (b.lo / Sc) := by push_cast; field_simp
      _ ≤ x * y := mul_le_mul hx.1 hy.1 (by positivity) hx0
  · calc x * y ≤ (a.hi / Sc) * (b.hi / Sc) := mul_le_mul hx.2 hy.2 hy0 (by positivity)
      _ = ((a.hi * b.hi : ℕ) : ℝ) / Sc / Sc := by push_cast; field_simp
      _ ≤ (cdiv (a.hi * b.hi) Sc : ℝ) / Sc := by gcongr; exact cdiv_ge Sc_pos

theorem mem_mulNat (hx : Pv.Mem x a) (n : ℕ) : Pv.Mem (x * n) (mulNat a n) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold Pv.Mem mulNat at *
  push_cast
  constructor
  · calc (a.lo : ℝ) * n / Sc = (a.lo / Sc) * n := by ring
      _ ≤ x * n := mul_le_mul_of_nonneg_right hx.1 hn
  · calc x * n ≤ (a.hi / Sc) * n := mul_le_mul_of_nonneg_right hx.2 hn
      _ = a.hi * n / Sc := by ring

theorem mem_divNat (hx : Pv.Mem x a) {n : ℕ} (hn : 0 < n) : Pv.Mem (x / n) (divNat a n) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Pv.Mem divNat at *
  constructor
  · calc ((a.lo / n : ℕ) : ℝ) / Sc ≤ ((a.lo : ℝ) / n) / Sc := by gcongr; exact div_ge hn
      _ = (a.lo / Sc) / n := by field_simp
      _ ≤ x / n := by gcongr; exact hx.1
  · calc x / n ≤ (a.hi / Sc) / n := by gcongr; exact hx.2
      _ = ((a.hi : ℝ) / n) / Sc := by field_simp
      _ ≤ (cdiv a.hi n : ℝ) / Sc := by gcongr; exact cdiv_ge hn

theorem mem_div (hx : Pv.Mem x a) (hy : Pv.Mem y b) (hb : 0 < b.lo) :
    Pv.Mem (x / y) (div a b) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hbl : (0 : ℝ) < b.lo := by exact_mod_cast hb
  have hbh : 0 < b.hi := lt_of_lt_of_le hb (by
    have := hy.lo_le_hi; exact_mod_cast this)
  have hbh' : (0 : ℝ) < b.hi := by exact_mod_cast hbh
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hy.1
  have hx0 := hx.nonneg
  unfold Pv.Mem div at *
  constructor
  · calc ((a.lo * Sc / b.hi : ℕ) : ℝ) / Sc ≤ ((a.lo * Sc : ℕ) : ℝ) / b.hi / Sc := by
          gcongr; exact div_ge hbh
      _ = (a.lo / Sc) / (b.hi / Sc) := by push_cast; field_simp
      _ ≤ x / y := by
          apply div_le_div₀ hx0 hx.1 (by positivity) hy.2
  · calc x / y ≤ (a.hi / Sc) / (b.lo / Sc) := by
          apply div_le_div₀ (by positivity) hx.2 (by positivity) hy.1
      _ = ((a.hi * Sc : ℕ) : ℝ) / b.lo / Sc := by push_cast; field_simp
      _ ≤ (cdiv (a.hi * Sc) b.lo : ℝ) / Sc := by gcongr; exact cdiv_ge hb

theorem mem_divSq (hx : Pv.Mem x a) {c : ℕ} (hc : 0 < c) :
    Pv.Mem (x / (((c : ℝ) / Sc) * ((c : ℝ) / Sc))) (divSq a c) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hcc : 0 < c * c := Nat.mul_pos hc hc
  have hcr : (0 : ℝ) < c := by exact_mod_cast hc
  have hx0 := hx.nonneg
  have hq : (0 : ℝ) < ((c : ℝ) / Sc) * ((c : ℝ) / Sc) := by positivity
  unfold Pv.Mem divSq at *
  constructor
  · calc ((a.lo * Sc * Sc / (c * c) : ℕ) : ℝ) / Sc
        ≤ ((a.lo * Sc * Sc : ℕ) : ℝ) / ((c * c : ℕ) : ℝ) / Sc := by
          gcongr; exact div_ge hcc
      _ = (a.lo / Sc) / (((c : ℝ) / Sc) * ((c : ℝ) / Sc)) := by push_cast; field_simp
      _ ≤ x / (((c : ℝ) / Sc) * ((c : ℝ) / Sc)) := div_le_div_of_nonneg_right hx.1 hq.le
  · calc x / (((c : ℝ) / Sc) * ((c : ℝ) / Sc)) ≤ (a.hi / Sc) / (((c : ℝ) / Sc) * ((c : ℝ) / Sc)) :=
          div_le_div_of_nonneg_right hx.2 hq.le
      _ = ((a.hi * Sc * Sc : ℕ) : ℝ) / ((c * c : ℕ) : ℝ) / Sc := by push_cast; field_simp
      _ ≤ (cdiv (a.hi * Sc * Sc) (c * c) : ℝ) / Sc := by gcongr; exact cdiv_ge hcc

theorem mem_sub (hx : Pv.Mem x a) (hy : Pv.Mem y b) (hxy : y ≤ x) :
    Pv.Mem (x - y) (sub a b) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  unfold Pv.Mem sub at *
  constructor
  · by_cases h : b.hi ≤ a.lo
    · rw [Nat.cast_sub h, sub_div]; linarith [hx.1, hy.2]
    · rw [Nat.sub_eq_zero_of_le (le_of_lt (not_le.1 h))]
      have : (a.lo : ℝ) < b.hi := by exact_mod_cast not_le.1 h
      have h2 : (a.lo : ℝ) / Sc ≤ (b.hi : ℝ) / Sc := by gcongr
      simp only [Nat.cast_zero, zero_div]; linarith [hx.1, hy.2]
  · by_cases h : b.lo ≤ a.hi
    · rw [Nat.cast_sub h, sub_div]; linarith [hx.2, hy.1]
    · exfalso
      have : (a.hi : ℝ) < b.lo := by exact_mod_cast not_le.1 h
      have h2 : (a.hi : ℝ) / Sc < (b.lo : ℝ) / Sc := by gcongr
      linarith [hx.2, hy.1]

theorem mem_const (n d : ℕ) (hd : 0 < d) : Pv.Mem ((n : ℝ) / d) (const n d) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  unfold Pv.Mem const
  constructor
  · calc ((n * Sc / d : ℕ) : ℝ) / Sc ≤ ((n * Sc : ℕ) : ℝ) / d / Sc := by
          gcongr; exact div_ge hd
      _ = n / d := by push_cast; field_simp
  · calc (n : ℝ) / d = ((n * Sc : ℕ) : ℝ) / d / Sc := by push_cast; field_simp
      _ ≤ (cdiv (n * Sc) d : ℝ) / Sc := by gcongr; exact cdiv_ge hd

theorem mem_one : Pv.Mem 1 one := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  unfold Pv.Mem one; constructor <;> field_simp <;> simp

theorem mem_zero : Pv.Mem 0 zero := by
  unfold Pv.Mem zero; simp

theorem mem_mono (hx : Pv.Mem x a) (hlo : b.lo ≤ a.lo) (hhi : a.hi ≤ b.hi) : Pv.Mem x b := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  unfold Pv.Mem at *
  constructor
  · have : (b.lo : ℝ) / Sc ≤ a.lo / Sc := by gcongr
    linarith [hx.1]
  · have : (a.hi : ℝ) / Sc ≤ b.hi / Sc := by gcongr
    linarith [hx.2]

end Pv

end Domains.Biology.ShapeConformationalRatio.Num
