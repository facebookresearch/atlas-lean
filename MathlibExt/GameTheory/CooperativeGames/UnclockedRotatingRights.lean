/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Reading two prices of a rotating use right without observing its clock -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.UnclockedRotatingRights

/-- **Normalized price of a recurring block of exclusive asset use.** With common
one-period survival $d$, a perpetual unit stream has normalized price one. The
first holder takes $a$ periods, the next holder takes $b$, and these blocks repeat.
The opening holder's price is the discounted first block repeated by a geometric
series. If the observed holder is second, its price is the complement. Both block
lengths are positive; the identity of the opening holder need not be observed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns divisions
of a common resource. The time shares and survival-price experiment are specified here. -/
def price (first : Bool) (d : ℝ) (a b : ℕ) :=
  let z := (1 - d ^ a) / (1 - d ^ (a + b))
  if first then z else 1 - z

/-- **Two survival prices distinguish the opening holder and the block-length ratio.**
Observe the same right at its unknown survival rate $d$ strictly between zero and
one and in a second market at $d^2$. The named holder starts exactly when its
second quote is higher. Two models with positive integer block lengths $(a,b)$
and $(c,f)$ and possibly different survival rates $d,e$ yield identical readings
exactly when their opening identities agree and $d^a=e^c$, $d^b=e^f$. In particular
the length ratios must then coincide. Conversely, multiplying both lengths by any
positive integer and using a survival rate whose corresponding power is the old
rate cannot be detected even with the two prices. No absolute calendar unit is
assumed known beyond the experiment relating the two survival rates.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares divisions.
The distinction between time shares and clock units is derived here. -/
theorem readings (first next : Bool) (d e : ℝ) (a b c f : ℕ)
    (hd : d ∈ Set.Ioo 0 1) (he : e ∈ Set.Ioo 0 1)
    (lengths : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < f) :
    let readout := fun k s i j => (price k s i j, price k (s ^ 2) i j)
    let X := readout first d a b; let Y := readout next e c f
    (X.1<X.2 ↔ first=true) ∧ (X=Y ↔ first=next ∧ d ^ a=e ^ c ∧ d ^ b=e ^ f) ∧
      (X=Y → a * f=c * b) := by
  intro readout X Y; obtain ⟨ap, bp, cp, fp⟩ := lengths
  let P := fun x y : ℝ => (1 - x) / (1 - x * y)
  have facts x y (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
      0<P x y ∧ P x y<1 ∧ P x y<P (x ^ 2) (y ^ 2) ∧
      P (x ^ 2) (y ^ 2) * (1 + x * y)=P x y * (1 + x) := by
    have xp := hx.1; have yp := hy.1
    have xy : x * y<1 := by nlinarith only [mul_pos xp (sub_pos.mpr hy.2), hx.2]
    have d1 := sub_pos.mpr xy
    have ds : 0<1 - x ^ 2 * y ^ 2 := by nlinarith only [mul_pos d1 (show 0<1 + x * y by positivity)]
    have E : P (x ^ 2) (y ^ 2) * (1 + x * y)=P x y * (1 + x) := by
      dsimp [P]; field_simp [ds.ne', d1.ne']; ring
    have pp : 0<P x y := div_pos (sub_pos.mpr hx.2) d1
    have lt : P x y<1 := (div_lt_one d1).2 (by nlinarith only [mul_pos hx.1 (sub_pos.mpr hy.2)])
    refine ⟨pp, lt, ?_, E⟩; by_contra no
    have le := mul_le_mul_of_nonneg_right (not_lt.mp no) (show 0≤1 + x * y by positivity)
    nlinarith only [le, E, mul_pos pp (mul_pos hx.1 (sub_pos.mpr hy.2))]
  have form k s i j : readout k s i j=
      if k then (P (s ^ i) (s ^ j), P ((s ^ i) ^ 2) ((s ^ j) ^ 2)) else
      (1 - P (s ^ i) (s ^ j), 1 - P ((s ^ i) ^ 2) ((s ^ j) ^ 2)) := by
    cases k <;> dsimp [readout, price, P] <;> simp [pow_add,← pow_mul, Nat.mul_comm 2]
  have pos s i (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hi : 0 < i) : s ^ i ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨pow_pos hs.1 _, pow_lt_one₀ hs.1.le hs.2 hi.ne'⟩
  have direction k s i j (hs : s ∈ Set.Ioo (0 : ℝ) 1) (hi : 0 < i) (hj : 0<j) :
      (readout k s i j).1<(readout k s i j).2 ↔ k=true := by
    rw [form]; have less := (facts _ _ (pos _ _ hs hi) (pos _ _ hs hj)).2.2.1
    cases k <;> simp <;> linarith only [less]
  have inject x y z v (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hy : y ∈ Set.Ioo (0 : ℝ) 1)
      (hz : z ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
      (one : P x y=P z v) (two : P (x ^ 2) (y ^ 2)=P (z ^ 2) (v ^ 2)) : x=z ∧ y=v := by
    let U := P z v; let W := P (z ^ 2) (v ^ 2); have data := facts z v hz hv
    have dl := facts x y hx hy; have e1 := dl.2.2.2; rw [one, two] at e1
    have m s t (hs : s ∈ Set.Ioo (0 : ℝ) 1) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
        P s t * (1 - s * t)=1 - s := by
      apply div_mul_cancel₀; nlinarith only [mul_pos hs.1 (sub_pos.mpr ht.2), hs.2]
    have left := m x y hx hy; rw [one] at left; have right := m z v hz hv
    change U * (1 - x * y)=1 - x at left; change U * (1 - z * v)=1 - z at right
    change W * (1 + x * y)=U * (1 + x) at e1
    have e2 : W * (1 + z * v)=U * (1 + z) := data.2.2.2
    have p : 0<W - U ^ 2 := by
      change 0<P (z ^ 2) (v ^ 2) - (P z v) ^ 2
      nlinarith only [data.2.2.1, mul_pos data.1 (sub_pos.mpr data.2.1)]
    have eq : (x * y - z * v) * (W - U ^ 2)=0 := by
      nlinarith only [e1, e2, congrArg (fun r : ℝ => U * r) left,
        congrArg (fun r : ℝ => U * r) right]
    have eqp := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right p.ne')
    rw [eqp] at left; have same : x=z := by linarith only [left, right]
    exact ⟨same, mul_left_cancel₀ hz.1.ne' (same ▸ eqp)⟩
  have rule : X=Y ↔ first=next ∧ d ^ a=e ^ c ∧ d ^ b=e ^ f := by
    constructor
    · intro same; have l := direction first d a b hd ap bp; have r := direction next e c f he cp fp
      change (X.1<X.2 ↔ first=true) at l; change (Y.1<Y.2 ↔ next=true) at r; rw [same] at l
      have equiv := l.symm.trans r
      have eq : first=next := by
        cases first <;> cases next <;> first | rfl | exact (equiv.mp rfl).symm | exact equiv.mpr rfl
      subst next; dsimp only [X, Y] at same; rw [form, form] at same
      apply And.intro rfl; apply inject _ _ _ _ (pos _ _ hd ap) (pos _ _ hd bp)
        (pos _ _ he cp) (pos _ _ he fp)
      all_goals cases first <;> simp only [Bool.false_eq_true,↓reduceIte,
        Prod.mk.injEq, sub_right_inj] at same
      all_goals first | exact same.1 | exact same.2
    · rintro ⟨rfl, l, r⟩; dsimp only [X, Y]; rw [form, form, l, r]
  refine ⟨direction first d a b hd ap bp, rule, ?_⟩
  intro equal; obtain ⟨_, l, r⟩ := rule.1 equal
  have u := congrArg Real.log l; have v := congrArg Real.log r; simp only [Real.log_pow] at u v
  have cross : ((a : ℝ) * f - (c : ℝ) * b) * Real.log d=0 := by
    nlinarith only [congrArg (fun z : ℝ => (f : ℝ) * z) u, congrArg (fun z : ℝ => (c : ℝ) * z) v]
  exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp cross).resolve_right (Real.log_neg hd.1 hd.2).ne)

end MathlibExt.GameTheory.UnclockedRotatingRights
