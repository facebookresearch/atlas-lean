/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ShapeConformationalRatio.Pv

/-! # Fixed-point enclosures of the exponential -/

@[expose] public section

namespace Domains.Biology.ShapeConformationalRatio.Num

open Pv

/- Taylor recursion: after `fuel` steps from index `i`, returns the partial sum and the last
term. -/
def taylorGo (z : Pv) : ℕ → ℕ → Pv → Pv → Pv × Pv
  | 0, _, term, acc => (acc, term)
  | fuel + 1, i, term, acc =>
    let term' := (term.mul z).divNat (i + 1)
    taylorGo z fuel (i + 1) term' (acc.add term')

/- Number of Taylor terms. -/
def NT : ℕ := 10

/- Enclosure of `exp z` for `0 ≤ z ≤ 1`. -/
def expSmall (z : Pv) : Pv :=
  let r := taylorGo z NT 0 Pv.one Pv.one
  let rem := (((r.2.mul z).divNat (NT + 1)).mulNat (NT + 2)).divNat (NT + 1)
  ⟨r.1.lo, r.1.hi + rem.hi⟩

theorem taylorGo_sound {z : Pv} {x : ℝ} (hx : Pv.Mem x z) :
    ∀ (fuel i : ℕ) (term acc : Pv),
      Pv.Mem (x ^ i / (i.factorial : ℝ)) term →
      Pv.Mem (∑ m ∈ Finset.range (i + 1), x ^ m / (m.factorial : ℝ)) acc →
      Pv.Mem (∑ m ∈ Finset.range (i + fuel + 1), x ^ m / (m.factorial : ℝ))
        (taylorGo z fuel i term acc).1 ∧
      Pv.Mem (x ^ (i + fuel) / ((i + fuel).factorial : ℝ)) (taylorGo z fuel i term acc).2 := by
  intro fuel
  induction fuel with
  | zero => intro i term acc ht ha; simpa [taylorGo] using And.intro ha ht
  | succ n ih =>
    intro i term acc ht ha
    have hterm : Pv.Mem (x ^ (i + 1) / ((i + 1).factorial : ℝ))
        ((term.mul z).divNat (i + 1)) := by
      have h1 := mem_divNat (mem_mul ht hx) (Nat.succ_pos i)
      convert h1 using 1
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    have hacc : Pv.Mem (∑ m ∈ Finset.range (i + 1 + 1), x ^ m / (m.factorial : ℝ))
        (acc.add ((term.mul z).divNat (i + 1))) := by
      rw [Finset.sum_range_succ]
      exact mem_add ha hterm
    have := ih (i + 1) _ _ hterm hacc
    simp only [taylorGo]
    have e1 : i + 1 + n + 1 = i + (n + 1) + 1 := by ring
    have e2 : i + 1 + n = i + (n + 1) := by ring
    rw [e1, e2] at this
    exact this

theorem expSmall_sound {z : Pv} {x : ℝ} (hx : Pv.Mem x z) (hz : z.hi ≤ Sc) :
    Pv.Mem (Real.exp x) (expSmall z) := by
  have hS : (0 : ℝ) < Sc := by exact_mod_cast Sc_pos
  have hx0 := hx.nonneg
  have hx1 : x ≤ 1 := by
    have h1 : (z.hi : ℝ) / Sc ≤ 1 := by
      rw [div_le_one hS]; exact_mod_cast hz
    linarith [hx.2]
  have h0 := taylorGo_sound hx NT 0 Pv.one Pv.one (by simpa using mem_one) (by simpa using mem_one)
  obtain ⟨hA, hT⟩ := h0
  simp only [zero_add] at hA hT
  have hrem := mem_divNat (mem_mulNat (mem_divNat (mem_mul hT hx) (Nat.succ_pos NT)) (NT + 2))
    (Nat.succ_pos NT)
  unfold expSmall
  constructor
  · have := Real.sum_le_exp_of_nonneg hx0 (NT + 1)
    exact le_trans hA.1 this
  · have hb := Real.exp_bound' hx0 hx1 (n := NT + 1) (Nat.succ_pos NT)
    have e : x ^ (NT + 1) * ((NT + 1 : ℕ) + 1) / (((NT + 1).factorial : ℝ) * (NT + 1 : ℕ)) =
        x ^ NT / (NT.factorial : ℝ) * x / (NT + 1 : ℕ) * (NT + 2 : ℕ) / (NT + 1 : ℕ) := by
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    have hb' := hb
    rw [e] at hb'
    have key := add_le_add hA.2 hrem.2
    refine le_trans hb' (le_trans key (le_of_eq ?_))
    push_cast
    rw [add_div]


/- Squaring. -/
def sqP (a : Pv) : Pv := a.mul a

/- Iterated squaring. -/
def iterSq : ℕ → Pv → Pv
  | 0, a => a
  | n + 1, a => iterSq n (sqP a)

theorem iterSq_sound (n : ℕ) :
    ∀ (a : Pv) (z : ℝ), Pv.Mem (Real.exp z) a →
      Pv.Mem (Real.exp (2 ^ n * z)) (iterSq n a) := by
  induction n with
  | zero => intro a z h; simpa [iterSq] using h
  | succ n ih =>
    intro a z h
    have h2 : Pv.Mem (Real.exp (2 * z)) (sqP a) := by
      have : Pv.Mem (Real.exp z * Real.exp z) (sqP a) := mem_mul h h
      rwa [← Real.exp_add, ← two_mul] at this
    have := ih (sqP a) (2 * z) h2
    simp only [iterSq]
    convert this using 2
    ring

/- The scaling exponent. -/
def kOf (x : ℕ) : ℕ := Nat.log2 (x / Sc + 1) + 15

/- Enclosure of `exp u` for `u ∈ [x.lo, x.hi] / Sc`. -/
def expPosIv (x : Pv) : Pv :=
  iterSq (kOf x.hi) (expSmall (x.divNat (2 ^ kOf x.hi)))

theorem cdiv_le_of_le {a b c : ℕ} (hb : 0 < b) (h : a ≤ c * b) : cdiv a b ≤ c := by
  unfold cdiv
  have : (a + b - 1) / b < c + 1 := by
    rw [Nat.div_lt_iff_lt_mul hb, add_mul, one_mul]
    generalize c * b = m at *
    omega
  omega

theorem kOf_spec (x : ℕ) : x < Sc * 2 ^ kOf x := by
  have h := Nat.lt_log2_self (n := x / Sc + 1)
  unfold kOf
  have h3 : 2 ^ (Nat.log2 (x / Sc + 1) + 1) ≤ 2 ^ (Nat.log2 (x / Sc + 1) + 15) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : x / Sc < 2 ^ (Nat.log2 (x / Sc + 1) + 15) := by omega
  rwa [Nat.div_lt_iff_lt_mul Sc_pos, mul_comm] at h2

theorem expPosIv_sound {x : Pv} {u : ℝ} (hu : Pv.Mem u x) : Pv.Mem (Real.exp u) (expPosIv x) := by
  have hk := kOf_spec x.hi
  set k := kOf x.hi with hkdef
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hz : Pv.Mem (u / (2 ^ k : ℕ)) (x.divNat (2 ^ k)) := mem_divNat hu (by positivity)
  have hzhi : (x.divNat (2 ^ k)).hi ≤ Sc := by
    change cdiv x.hi (2 ^ k) ≤ Sc
    exact cdiv_le_of_le (by positivity) hk.le
  have h1 := expSmall_sound hz hzhi
  have h3 := iterSq_sound k _ _ h1
  unfold expPosIv
  convert h3 using 2
  push_cast
  field_simp

theorem expSmall_lo_ge (z : Pv) : Sc ≤ (expSmall z).lo := by
  have key : ∀ (fuel i : ℕ) (term acc : Pv), Sc ≤ acc.lo →
      Sc ≤ (taylorGo z fuel i term acc).1.lo := by
    intro fuel
    induction fuel with
    | zero => intro i term acc h; simpa [taylorGo] using h
    | succ n ih =>
      intro i term acc h
      simp only [taylorGo]
      exact ih _ _ _ (by simp only [Pv.add]; omega)
  exact key NT 0 Pv.one Pv.one (by simp [Pv.one])

theorem iterSq_lo_ge (n : ℕ) : ∀ a : Pv, Sc ≤ a.lo → Sc ≤ (iterSq n a).lo := by
  induction n with
  | zero => intro a h; simpa [iterSq] using h
  | succ n ih =>
    intro a h
    simp only [iterSq]
    apply ih
    simp only [sqP, Pv.mul]
    rw [Nat.le_div_iff_mul_le Sc_pos]
    nlinarith [Sc_pos]

theorem expPosIv_lo_ge (x : Pv) : Sc ≤ (expPosIv x).lo :=
  iterSq_lo_ge _ _ (expSmall_lo_ge _)

/- Enclosure of `exp (-u)`. -/
def expNegIv (x : Pv) : Pv := Pv.div Pv.one (expPosIv x)

theorem expNegIv_sound {x : Pv} {u : ℝ} (hu : Pv.Mem u x) :
    Pv.Mem (Real.exp (-u)) (expNegIv x) := by
  have := mem_div mem_one (expPosIv_sound hu) (lt_of_lt_of_le Sc_pos (expPosIv_lo_ge x))
  rw [Real.exp_neg]
  simpa [one_div, expNegIv] using this

end Domains.Biology.ShapeConformationalRatio.Num
