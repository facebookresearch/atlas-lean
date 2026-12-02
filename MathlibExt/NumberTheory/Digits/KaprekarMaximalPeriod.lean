/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
public import Mathlib.Dynamics.PeriodicPts.Defs
public import MathlibExt.NumberTheory.Digits.KaprekarProjectiveOrderTotient
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import MathlibExt.NumberTheory.Digits.KaprekarStructuralClassification
import Mathlib.Tactic.NormNum

/-!
# Maximal four-digit Kaprekar periods in odd bases

We define the four-digit Kaprekar map and its state space. In odd bases `B > 3`, we
bound cycle lengths by `(B - 1) / 2` and characterize when a cycle attains this bound.
When the bound is attained, we count the points with maximal period by the cyclic
distances between the projective classes of their two coordinates.

## References

* Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar Dynamics in
  Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7, pp. 1–21,
  Theorem 1 (the eventual odd-coordinate states), Corollary 3 (the maximal period),
and Corollary 5 and §5.2 (the maximal-cycle count, pp. 5 and 18).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The four-digit Kaprekar map in difference coordinates.** For a base $B$ and a pair of
natural numbers $(d_1, d_2)$, the map $K_B$ forms the list of four digits
$[d_1 - 1, B - 1, B - 1, B - d_1]$ if $d_2 = 0$ and $[d_1, d_2 - 1, B - d_2 - 1, B - d_1]$ if
$d_2 > 0$, sorts it decreasingly as $a_1 \ge a_2 \ge a_3 \ge a_4$, and sets
$K_B(d_1, d_2) = (a_1 - a_4, a_2 - a_3)$. Subtraction of natural numbers is truncated at $0$;
for $1 \le d_1 < B$ and $0 \le d_2 \le d_1$ no truncation occurs.

For such $(d_1, d_2)$ the list holds the digits of the Kaprekar difference (largest minus
smallest arrangement) of any four-digit base-$B$ string with difference coordinates
$(d_1, d_2)$, as in paper displays (5) and (6).

Source: Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar
Dynamics in Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7,
Section 2.1. -/
public def kaprekarFourDigitStep (B : ℕ) (d : ℕ × ℕ) : ℕ × ℕ :=
  match List.insertionSort (· ≥ ·)
    (if d.2 = 0 then [d.1 - 1, B - 1, B - 1, B - d.1]
      else [d.1, d.2 - 1, B - d.2 - 1, B - d.1]) with
  | [a, b, c, e] => (a - e, b - c)
  | _ => (0, 0)

/-- **Sample values of the four-digit Kaprekar map.** The four-digit Kaprekar map satisfies
$K_{11}(5, 1) = (9, 1)$, $K_{11}(6, 0) = (5, 5)$ and $K_{11}(5, 5) = (2, 0)$ in base $11$, and
$K_7(3, 1) = (5, 1)$, $K_7(5, 1) = (5, 3)$ and $K_7(5, 3) = (3, 1)$ in base $7$.

In particular $(3, 1) \mapsto (5, 1) \mapsto (5, 3) \mapsto (3, 1)$ is a terminal cycle of $K_7$.

Source: Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar
Dynamics in Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7,
Examples 7, 12 and 18. -/
public theorem kaprekarFourDigitStep_examples :
    kaprekarFourDigitStep 11 (5, 1) = (9, 1) ∧ kaprekarFourDigitStep 11 (6, 0) = (5, 5) ∧
      kaprekarFourDigitStep 11 (5, 5) = (2, 0) ∧ kaprekarFourDigitStep 7 (3, 1) = (5, 1) ∧
      kaprekarFourDigitStep 7 (5, 1) = (5, 3) ∧ kaprekarFourDigitStep 7 (5, 3) = (3, 1) := by
  simp [kaprekarFourDigitStep, List.insertionSort_cons, List.orderedInsert_cons]

/-- **The fixed point $(3,1)$ in base five.** The four-digit Kaprekar map sends the
base-five difference coordinates $(3,1)$ to themselves. -/
public theorem kaprekarFourDigitStep_five_fixed :
    kaprekarFourDigitStep 5 (3, 1) = (3, 1) := by
  simp [kaprekarFourDigitStep, List.insertionSort_cons, List.orderedInsert_cons]

/-- **The four-digit Kaprekar state space.** For a base $B$, the state space $X_B$ is the finite
set of pairs of natural numbers $(d_1, d_2)$ with $1 \le d_1 < B$ and $0 \le d_2 \le d_1$.

A nonconstant four-digit base-$B$ string with sorted digits $a_1 \ge a_2 \ge a_3 \ge a_4$ has
difference coordinates $(d_1, d_2) = (a_1 - a_4, a_2 - a_3)$, a point of $X_B$.

Source: Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar
Dynamics in Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7,
display (2). -/
public def kaprekarFourDigitStates (B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range B ×ˢ Finset.range B).filter fun d => 1 ≤ d.1 ∧ d.2 ≤ d.1

/-- **Sizes of the Kaprekar state spaces in bases 3 and 7.** The four-digit Kaprekar state spaces
satisfy $|X_3| = 5$ and $|X_7| = 27$.

Both values agree with the general count $|X_B| = (B - 1)(B + 2)/2$.

Source: Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar
Dynamics in Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7,
display (2) and the proof of Corollary 27. -/
public theorem kaprekarFourDigitStates_card_examples :
    (kaprekarFourDigitStates 3).card = 5 ∧ (kaprekarFourDigitStates 7).card = 27 := by
  decide

end

open Function

namespace kaprekar_minimalPeriod_le_and_eq_iff

private def stableStates (B : ℕ) : Set (ℕ × ℕ) :=
  {d | (1 ≤ d.1 ∧ d.1 < B ∧ d.2 ≤ d.1) ∧ d.2 < d.1 ∧ 0 < d.2 ∧ Odd d.1 ∧ Odd d.2}

/-- **Membership in the four-digit state space.** A natural-number pair belongs to the base-$B$
state space exactly when its first coordinate is in $[1,B)$ and its second does not exceed
the first. -/
public theorem _root_.MetaMathlibExt.mem_fourDigitStates {B : ℕ} {d : ℕ × ℕ} :
    d ∈ kaprekarFourDigitStates B ↔ 1 ≤ d.1 ∧ d.1 < B ∧ d.2 ≤ d.1 := by
  simp only [kaprekarFourDigitStates, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- **Coordinates of periodic states in odd bases.** For odd $B > 3$, a periodic state
$(d_1,d_2)$ of the four-digit Kaprekar map in the base-$B$ state space satisfies
$0 < d_2 < d_1$ and both coordinates are odd. -/
public theorem _root_.MetaMathlibExt.kaprekar_periodic_state_strict_odd {B : ℕ}
    (hB : Odd B) (hB3 : 3 < B) {d : ℕ × ℕ} (hd : d ∈ kaprekarFourDigitStates B)
    (hp : d ∈ periodicPts (kaprekarFourDigitStep B)) :
    (1 ≤ d.1 ∧ d.1 < B ∧ d.2 ≤ d.1) ∧ d.2 < d.1 ∧ 0 < d.2 ∧ Odd d.1 ∧ Odd d.2 := by
  obtain ⟨hstable, henter, -, -, -, -, -⟩ := four_digit_kaprekar_structural_classification B hB hB3
  have hmaps : Set.MapsTo (kaprekarFourDigitStep B) (stableStates B) (stableStates B) := hstable
  have henter' : Set.MapsTo (kaprekarFourDigitStep B)^[3]
      {d | 1 ≤ d.1 ∧ d.1 < B ∧ d.2 ≤ d.1} (stableStates B) := henter
  let k := minimalPeriod (kaprekarFourDigitStep B) d
  have hk : 0 < k := minimalPeriod_pos_of_mem_periodicPts hp
  have hperiod := (isPeriodicPt_minimalPeriod (kaprekarFourDigitStep B) d).mul_const 3
  have h := hmaps.iterate (k * 3 - 3) (henter' (mem_fourDigitStates.mp hd))
  rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : 3 ≤ k * 3), hperiod.eq] at h
  exact h

private theorem minimalPeriod_eq_of_semiconj {α β : Type*} {f : α → α} {g : β → β}
    {s : Set α} (hf : Set.MapsTo f s s) {e : s → β} (he : Injective e)
    (h : Semiconj e (hf.restrict f s s) g) (x : s) :
    minimalPeriod f x.val = minimalPeriod g (e x) := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change f^[n] x.val = x.val ↔ g^[n] (e x) = e x
  rw [← h.iterate_right n x, he.eq_iff, ← hf.coe_iterate_restrict x n]
  exact Subtype.ext_iff.symm

private theorem period_lt_two_in_base_five {d : ℕ × ℕ} (hd : d ∈ stableStates 5) :
    minimalPeriod (kaprekarFourDigitStep 5) d < 2 := by
  obtain ⟨a, b⟩ := d
  change (1 ≤ a ∧ a < 5 ∧ b ≤ a) ∧ b < a ∧ 0 < b ∧ Odd a ∧ Odd b at hd
  obtain ⟨⟨-, ha, -⟩, hab, hb, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hd
  have h : (a, b) = (3, 1) := Prod.ext (by omega) (by omega)
  have hfixed : IsFixedPt (kaprekarFourDigitStep 5) (3, 1) := kaprekarFourDigitStep_five_fixed
  rw [h, minimalPeriod_eq_one_iff_isFixedPt.mpr hfixed]
  decide

private def double (B : ℕ) (S : Finset (Finset (ZMod B))) : Finset (Finset (ZMod B)) :=
  S.image fun C => C.image (· * 2)

private def projectiveClass {B : ℕ} (x : ZMod B) : Finset (ZMod B) := {x, -x}

private def adjacentPair {B : ℕ} (x : ZMod B) : Finset (Finset (ZMod B)) :=
  {projectiveClass x, projectiveClass (x * 2)}

private theorem iterate_adjacentPair (B n : ℕ) :
    (double B)^[n] (adjacentPair 1) = adjacentPair ((2 : ZMod B) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ]
    simp [double, adjacentPair, projectiveClass, neg_mul]

private theorem eq_or_eq_neg_of_class_eq {B : ℕ} {x y : ZMod B}
    (h : projectiveClass x = projectiveClass y) : x = y ∨ x = -y := by
  have hx : x ∈ projectiveClass y := h ▸ Finset.mem_insert_self _ _
  simpa [projectiveClass] using hx

private theorem natCast_ne_one_and_ne_neg_one {B k : ℕ} (hk : 1 < k) (hB : k + 1 < B) :
    (k : ZMod B) ≠ 1 ∧ (k : ZMod B) ≠ -1 := by
  constructor
  · intro h
    have hm := (ZMod.natCast_eq_natCast_iff' k 1 B).mp (by simpa only [Nat.cast_one] using h)
    rw [Nat.mod_eq_of_lt (by omega : k < B), Nat.mod_eq_of_lt (by omega : 1 < B)] at hm
    omega
  · intro h
    have hz : ((k + 1 : ℕ) : ZMod B) = 0 := by simp [h]
    exact hB.not_ge (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz))

private theorem class_two_ne_class_one {B : ℕ} (hB7 : 7 ≤ B) :
    projectiveClass (2 : ZMod B) ≠ projectiveClass 1 := by
  intro h
  obtain ⟨hpos, hneg⟩ := natCast_ne_one_and_ne_neg_one (B := B) (k := 2) (by decide) (by omega)
  exact (eq_or_eq_neg_of_class_eq h).elim hpos hneg

private theorem adjacentPair_one_mem {B : ℕ} (hB7 : 7 ≤ B) :
    (adjacentPair (1 : ZMod B)).card = 2 ∧
      ∀ C ∈ adjacentPair (1 : ZMod B), ∃ x : ZMod B, x ≠ 0 ∧ C = {x, -x} := by
  have : Fact (1 < B) := ⟨by omega⟩
  rw [adjacentPair, one_mul]
  refine ⟨by simp [(class_two_ne_class_one hB7).symm], ?_⟩
  intro C hC
  simp only [Finset.mem_insert, Finset.mem_singleton] at hC
  rcases hC with rfl | rfl
  · exact ⟨1, one_ne_zero, rfl⟩
  · refine ⟨2, ?_, rfl⟩
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 B).mp h)
    omega

private theorem period_adjacentPair_eq_projectiveOrderTwo {B : ℕ} (hB : Odd B)
    (hB7 : 7 ≤ B) : minimalPeriod (double B) (adjacentPair 1) = projectiveOrderTwo B := by
  let n := minimalPeriod (double B) (adjacentPair 1)
  obtain ⟨hn, hupper⟩ := projective_doubling_minimalPeriod_le_projectiveOrderTwo B hB
    (by omega) _ (adjacentPair_one_mem hB7)
  have hfix := iterate_minimalPeriod (f := double B) (x := adjacentPair 1)
  rw [iterate_adjacentPair] at hfix
  let a : ZMod B := 2 ^ n
  change adjacentPair a = adjacentPair 1 at hfix
  have hmem {C : Finset (ZMod B)} (hC : C ∈ adjacentPair (1 : ZMod B)) :
      C = projectiveClass a ∨ C = projectiveClass (a * 2) := by
    rw [← hfix] at hC
    simpa only [adjacentPair, Finset.mem_insert, Finset.mem_singleton] using hC
  have h1 : projectiveClass (1 : ZMod B) ∈ adjacentPair 1 := by simp [adjacentPair]
  refine le_antisymm hupper (projectiveOrderTwo_le_of_pow hn ?_)
  rcases hmem h1 with h1 | h1
  · exact eq_or_eq_neg_of_class_eq h1.symm
  · -- Swapping the two classes would make 4 congruent to 1 or -1.
    have h2 : projectiveClass (2 : ZMod B) ∈ adjacentPair 1 := by simp [adjacentPair]
    have ha2 := eq_or_eq_neg_of_class_eq
      ((hmem h2).resolve_right (fun h => class_two_ne_class_one hB7 (h.trans h1.symm))).symm
    have ha1 := eq_or_eq_neg_of_class_eq h1.symm
    obtain ⟨hpos, hneg⟩ :=
      natCast_ne_one_and_ne_neg_one (B := B) (k := 4) (by decide) (by omega)
    exfalso
    rcases ha2 with ha | ha
    · rw [ha, show (2 : ZMod B) * 2 = 4 by norm_num] at ha1
      exact ha1.elim hpos hneg
    · rw [ha, neg_mul, show (2 : ZMod B) * 2 = 4 by norm_num] at ha1
      exact ha1.elim (fun h => hneg (neg_eq_iff_eq_neg.mp h))
        (fun h => hpos (neg_injective h))

end kaprekar_minimalPeriod_le_and_eq_iff

open kaprekar_minimalPeriod_le_and_eq_iff

/-- **Maximal Kaprekar cycle length in odd bases.** Let $B > 3$ be odd, let $K_B$ be the
four-digit Kaprekar map and $X_B$ its state space, and let $\lambda(B)$ be the projective order
of $2$ modulo $B$. Every point of $X_B$ that is periodic for $K_B$ has minimal period at most
$(B - 1)/2$. Moreover, some point of $X_B$ has minimal period exactly $(B - 1)/2$ under $K_B$
if and only if $B \ge 7$, $B$ is prime and $\lambda(B) = (B - 1)/2$.

Source: Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar
Dynamics in Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7,
Corollary 3 (`jis-2026-26.4.7-cor-3`). -/
public theorem kaprekar_minimalPeriod_le_and_eq_iff (B : ℕ) (hB : Odd B)
    (hB3 : 3 < B) :
    (∀ d ∈ kaprekarFourDigitStates B, d ∈ Function.periodicPts (kaprekarFourDigitStep B) →
      Function.minimalPeriod (kaprekarFourDigitStep B) d ≤ (B - 1) / 2) ∧
      ((∃ d ∈ kaprekarFourDigitStates B,
          Function.minimalPeriod (kaprekarFourDigitStep B) d = (B - 1) / 2) ↔
        7 ≤ B ∧ B.Prime ∧ projectiveOrderTwo B = (B - 1) / 2) := by
  obtain ⟨hstable, -, -, -, e, he, hconj⟩ :=
    four_digit_kaprekar_structural_classification B hB hB3
  have hperiod (d : stableStates B) :
      minimalPeriod (kaprekarFourDigitStep B) d.val =
        minimalPeriod (double B) (e d).val := by
    apply minimalPeriod_eq_of_semiconj hstable (e := fun x => (e x).val)
      (fun _ _ h => e.injective (Subtype.ext h)) _ d
    intro x
    exact (hconj x).trans (congrArg (double B) (he x).symm)
  have horder {d : ℕ × ℕ} (hd : d ∈ kaprekarFourDigitStates B)
      (hp : d ∈ periodicPts (kaprekarFourDigitStep B)) :
      minimalPeriod (kaprekarFourDigitStep B) d ≤ projectiveOrderTwo B := by
    let x : stableStates B := ⟨d, kaprekar_periodic_state_strict_odd hB hB3 hd hp⟩
    exact (hperiod x).le.trans
      (projective_doubling_minimalPeriod_le_projectiveOrderTwo B hB hB3 _ (e x).property).2
  have htot := projectiveOrderTwo_le_totient_div_two B hB hB3
  have htot_lt := Nat.totient_lt B (by omega)
  have hbound : projectiveOrderTwo B ≤ (B - 1) / 2 := by omega
  refine ⟨fun d hd hp => (horder hd hp).trans hbound, ?_⟩
  constructor
  · rintro ⟨d, hd, hmax⟩
    have hp : d ∈ periodicPts (kaprekarFourDigitStep B) :=
      minimalPeriod_pos_iff_mem_periodicPts.mp (by omega)
    have hlarge : 7 ≤ B := by
      by_contra! hsmall
      have hfive : B = 5 := by obtain ⟨k, hk⟩ := hB; omega
      subst B
      exact (period_lt_two_in_base_five (kaprekar_periodic_state_strict_odd hB hB3 hd hp)).ne hmax
    have hle := horder hd hp
    have hprime : B.Prime := (Nat.totient_eq_iff_prime (by omega)).mp (by
      obtain ⟨k, hk⟩ := hB
      omega)
    exact ⟨hlarge, hprime, by omega⟩
  · rintro ⟨hlarge, -, hmax⟩
    let d : stableStates B := e.symm ⟨adjacentPair (1 : ZMod B), adjacentPair_one_mem hlarge⟩
    have hs : (e d).val = adjacentPair (1 : ZMod B) := by
      exact congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨d.val, mem_fourDigitStates.mpr d.property.1, ?_⟩
    rw [hperiod d, hs, period_adjacentPair_eq_projectiveOrderTwo hB hlarge, hmax]

namespace KaprekarCycleCount

-- The shortest signed representative of a nonzero class lies between 1 and `(B - 1) / 2`.
private theorem class_has_small_rep {B : ℕ} [NeZero B] (hB : Odd B) {x : ZMod B}
    (hx : x ≠ 0) :
    ∃ k ∈ Finset.Icc 1 ((B - 1) / 2), projectiveClass x = projectiveClass (k : ZMod B) := by
  have : NeZero x := ⟨hx⟩
  have hx' : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
  have hlt := ZMod.val_lt x
  obtain ⟨a, ha⟩ := hB
  by_cases h : x.val ≤ (B - 1) / 2
  · exact ⟨x.val, Finset.mem_Icc.mpr ⟨hx', h⟩, by rw [ZMod.natCast_zmod_val]⟩
  · refine ⟨(-x).val, Finset.mem_Icc.mpr ?_, ?_⟩
    · rw [ZMod.val_neg_of_ne_zero]
      omega
    · rw [ZMod.natCast_zmod_val]
      simp [projectiveClass, Finset.pair_comm]

private def classAt (B q : ℕ) (i : ZMod q) : Finset (ZMod B) :=
  projectiveClass ((2 : ZMod B) ^ i.val)

private theorem classAt_injective {B q : ℕ} [NeZero q] (h2 : IsUnit (2 : ZMod B))
    (hq : projectiveOrderTwo B = q) : Injective (classAt B q) := by
  intro i j h
  apply ZMod.val_injective q
  have hnot {a b : ℕ} (hab : a < b) (hb : b < q)
      (hc : projectiveClass ((2 : ZMod B) ^ a) = projectiveClass (2 ^ b)) : False := by
    have hp : (2 : ZMod B) ^ b = 2 ^ a * 2 ^ (b - a) := by
      rw [← pow_add, Nat.add_sub_of_le hab.le]
    have hsign := eq_or_eq_neg_of_class_eq hc.symm
    rw [hp] at hsign
    have hmin : projectiveOrderTwo B ≤ b - a := by
      apply projectiveOrderTwo_le_of_pow (by omega)
      rcases hsign with hpos | hneg
      · exact Or.inl ((h2.pow a).mul_left_cancel (hpos.trans (mul_one _).symm))
      · exact Or.inr ((h2.pow a).mul_left_cancel (hneg.trans (by simp)))
    omega
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (hnot hlt (ZMod.val_lt j) h).elim
  · exact heq
  · exact (hnot hgt (ZMod.val_lt i) h.symm).elim

private theorem classAt_succ {B q : ℕ} [NeZero B] [NeZero q] (hB : Odd B)
    (hq : projectiveOrderTwo B = q) (i : ZMod q) :
    (classAt B q i).image (· * 2) = classAt B q (i + 1) := by
  have hadd : i + 1 = ((i.val + 1 : ℕ) : ZMod q) := by simp
  have hv := ZMod.val_lt i
  simp only [classAt, projectiveClass, Finset.image_insert, Finset.image_singleton, neg_mul,
    ← pow_succ, hadd, ZMod.val_natCast]
  by_cases h : i.val + 1 < q
  · rw [Nat.mod_eq_of_lt h]
  · have he : i.val + 1 = q := by omega
    rw [he, Nat.mod_self, pow_zero, ← hq]
    obtain ⟨-, h | h⟩ := projectiveOrderTwo_pos_and_pow hB <;> simp [h, Finset.pair_comm]

private theorem classAt_covers {B q : ℕ} [NeZero B] [NeZero q] [Nontrivial (ZMod B)] (hB : Odd B)
    (hq : q = (B - 1) / 2) (h₂ : IsUnit (2 : ZMod B)) (hf : Injective (classAt B q))
    {x : ZMod B} (hx : x ≠ 0) : ∃ i : ZMod q, classAt B q i = projectiveClass x := by
  let C := (Finset.Icc 1 q).image fun k : ℕ => projectiveClass (k : ZMod B)
  let E := Finset.univ.image (classAt B q)
  have hsub : E ⊆ C := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, hk, he⟩ := class_has_small_rep hB ((h₂.pow i.val).ne_zero)
    exact Finset.mem_image.mpr ⟨k, hq ▸ hk, he.symm⟩
  have hc : C.card ≤ q := Finset.card_image_le.trans (by rw [Nat.card_Icc]; omega)
  have he : E.card = q := by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ZMod.card]
  obtain ⟨k, hk, heq⟩ := class_has_small_rep hB hx
  have hm : projectiveClass x ∈ C := Finset.mem_image.mpr ⟨k, hq ▸ hk, heq.symm⟩
  rw [← Finset.eq_of_subset_of_card_le hsub (he ▸ hc)] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
  exact ⟨i, hi⟩

private theorem iterate_class_pair {B q : ℕ} (f : ZMod q → Finset (ZMod B))
    (hf : ∀ i, (f i).image (· * 2) = f (i + 1)) (i j : ZMod q) (k : ℕ) :
    (double B)^[k] {f i, f j} = {f (i + k), f (j + k)} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih]
    simp [double, hf, Nat.cast_succ, add_assoc]

private theorem eq_of_short_pair_eq {B q : ℕ} (f : ZMod q → Finset (ZMod B)) (hf : Injective f)
    {i j : ZMod q} {d e : ℕ} (hd : 0 < d) (hds : 2 * d < q) (he : 0 < e) (hes : 2 * e < q)
    (h : ({f i, f (i + d)} : Finset _) = {f j, f (j + e)}) : i = j ∧ d = e := by
  have h' : ({f i, f (i + d)} : Set _) = {f j, f (j + e)} := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      congrArg (fun S : Finset (Finset (ZMod B)) => (S : Set (Finset (ZMod B)))) h
  rcases Set.pair_eq_pair_iff.mp h' with ⟨hi, hde⟩ | ⟨hi, hswap⟩
  · have hij := hf hi
    have hcast := add_left_cancel (hij ▸ hf hde)
    exact ⟨hij, by simpa [ZMod.val_natCast_of_lt (by omega : d < q),
      ZMod.val_natCast_of_lt (by omega : e < q)] using congrArg ZMod.val hcast⟩
  · have hsum : ((d + e : ℕ) : ZMod q) = 0 := by
      have hcancel := hf hswap
      rw [hf hi, add_assoc, add_comm (e : ZMod q), add_eq_left] at hcancel
      simpa using hcancel
    have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hsum
    have := Nat.le_of_dvd (by omega : 0 < d + e) hdvd
    omega

private theorem short_pair_period {B q : ℕ} (f : ZMod q → Finset (ZMod B)) (hf : Injective f)
    (hs : ∀ i, (f i).image (· * 2) = f (i + 1)) (i : ZMod q) {d : ℕ}
    (hd : 0 < d) (hds : 2 * d < q) : minimalPeriod (double B) {f i, f (i + d)} = q := by
  have hperiod : IsPeriodicPt (double B) q {f i, f (i + d)} := by
    change (double B)^[q] _ = _
    rw [iterate_class_pair f hs, ZMod.natCast_self, add_zero, add_zero]
  have hq : 0 < q := by omega
  have hpos := hperiod.minimalPeriod_pos hq
  have hfix := iterate_minimalPeriod (f := double B) (x := {f i, f (i + d)})
  rw [iterate_class_pair f hs, add_right_comm i (d : ZMod q)] at hfix
  have hi := (eq_of_short_pair_eq f hf hd hds hd hds hfix).1
  have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp (add_eq_left.mp hi)
  exact le_antisymm (hperiod.minimalPeriod_le hq) (Nat.le_of_dvd hpos hdvd)

-- A pair of full period has a short orientation. At exactly half the circumference, rotation
-- by the distance exchanges the endpoints, so this case cannot have full period.
private theorem exists_short_orientation {B q : ℕ} [NeZero q] (f : ZMod q → Finset (ZMod B))
    (hs : ∀ i, (f i).image (· * 2) = f (i + 1)) {i j : ZMod q} (hij : i ≠ j)
    (hp : minimalPeriod (double B) {f i, f j} = q) :
    ∃ (k : ZMod q) (d : ℕ), 0 < d ∧ 2 * d < q ∧
      ({f i, f j} : Finset _) = {f k, f (k + d)} := by
  let d := (j - i).val
  have hd0 : 0 < d := Nat.pos_of_ne_zero ((ZMod.val_eq_zero _).not.mpr
    (sub_ne_zero.mpr hij.symm))
  have hdq : d < q := ZMod.val_lt _
  have hji : i + (d : ZMod q) = j := by
    dsimp [d]
    rw [ZMod.natCast_zmod_val, add_sub_cancel]
  rcases lt_trichotomy (2 * d) q with h | h | h
  · exact ⟨i, d, hd0, h, by rw [hji]⟩
  · have hz : ((d : ZMod q) + (d : ZMod q)) = 0 := by
      rw [← Nat.cast_add, ← two_mul, h, ZMod.natCast_self]
    have hback : j + (d : ZMod q) = i := by rw [← hji, add_assoc, hz, add_zero]
    have hper : IsPeriodicPt (double B) d {f i, f j} := by
      change (double B)^[d] _ = _
      rw [iterate_class_pair f hs, hji, hback, Finset.pair_comm]
    have hle := hper.minimalPeriod_le hd0
    omega
  · have hback : j + ((q - d : ℕ) : ZMod q) = i := by
      rw [← hji, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le hdq.le, ZMod.natCast_self, add_zero]
    exact ⟨j, q - d, by omega, by omega, by rw [hback, Finset.pair_comm]⟩

end KaprekarCycleCount

open KaprekarCycleCount

/-- **Number of Kaprekar cycles of maximal length.** Let $B > 3$ be odd, let $K_B$ be the
four-digit Kaprekar map and $X_B$ its state space, and put $q = (B - 1)/2$. If some point of
$X_B$ has minimal period $q$ under $K_B$, then exactly $q \lfloor (q - 1)/2 \rfloor$ points of
$X_B$ have minimal period $q$ under $K_B$.

Equivalently, $K_B$ then has exactly $\lfloor (q - 1)/2 \rfloor$ terminal cycles of length $q$
on $X_B$.

Source: Evan Chen, Ken Ono, Richard E. Schwartz, and Dinesh Thakur, *Four-Digit Kaprekar
Dynamics in Odd Bases*, Journal of Integer Sequences 29 (2026), Article 26.4.7,
Corollary 5 (`jis-2026-26.4.7-cor-5`). -/
public theorem kaprekar_card_maximal_cycles (B : ℕ) (hB : Odd B) (hB3 : 3 < B)
    (heq : ∃ d ∈ kaprekarFourDigitStates B,
      Function.minimalPeriod (kaprekarFourDigitStep B) d = (B - 1) / 2) :
    ((kaprekarFourDigitStates B).filter fun d =>
        Function.minimalPeriod (kaprekarFourDigitStep B) d = (B - 1) / 2).card =
      (B - 1) / 2 * (((B - 1) / 2 - 1) / 2) := by
  classical
  let q := (B - 1) / 2
  obtain ⟨hB7, hprime, horder⟩ := (kaprekar_minimalPeriod_le_and_eq_iff B hB hB3).2.mp heq
  have hq : 0 < q := by dsimp [q]; omega
  have : NeZero q := ⟨hq.ne'⟩
  have : Fact B.Prime := ⟨hprime⟩
  have : NeZero B := ⟨by omega⟩
  have h2 : IsUnit (2 : ZMod B) :=
    (ZMod.isUnit_iff_coprime 2 B).mpr (Nat.coprime_two_left.mpr hB)
  let f := classAt B q
  have hfi : Injective f := classAt_injective h2 horder
  have hfs : ∀ i, (f i).image (· * 2) = f (i + 1) := classAt_succ hB horder
  obtain ⟨hstable, -, -, -, e, he, hconj⟩ :=
    four_digit_kaprekar_structural_classification B hB hB3
  have hmaps : Set.MapsTo (kaprekarFourDigitStep B) (stableStates B) (stableStates B) := hstable
  have hperiod (d : stableStates B) :
      minimalPeriod (kaprekarFourDigitStep B) d.val = minimalPeriod (double B) (e d).val := by
    apply minimalPeriod_eq_of_semiconj hmaps (e := fun x => (e x).val)
      (fun _ _ h => e.injective (Subtype.ext h)) _ d
    intro x
    exact (hconj x).trans (congrArg (double B) (he x).symm)
  let A := ZMod q × Fin ((q - 1) / 2)
  let S := (kaprekarFourDigitStates B).filter fun d => minimalPeriod (kaprekarFourDigitStep B) d = q
  let raw (p : A) : Finset (Finset (ZMod B)) := {f p.1, f (p.1 + (p.2.val + 1 : ℕ))}
  have hraw (p : A) : (raw p).card = 2 ∧
      ∀ C ∈ raw p, ∃ x : ZMod B, x ≠ 0 ∧ C = {x, -x} := by
    have hp := p.2.isLt
    have hne : f p.1 ≠ f (p.1 + (p.2.val + 1 : ℕ)) := by
      intro h
      have hz := (ZMod.natCast_eq_zero_iff _ _).mp (add_eq_left.mp (hfi h).symm)
      have := Nat.le_of_dvd (Nat.succ_pos p.2.val) hz
      omega
    refine ⟨Finset.card_pair hne, ?_⟩
    intro C hC
    simp only [raw, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · exact ⟨_, (h2.pow _).ne_zero, rfl⟩
    · exact ⟨_, (h2.pow _).ne_zero, rfl⟩
  let pull (p : A) : stableStates B := e.symm ⟨raw p, hraw p⟩
  have hpull (p : A) : (e (pull p)).val = raw p :=
    congrArg Subtype.val (e.apply_symm_apply _)
  let g (p : A) : S := ⟨(pull p).val, Finset.mem_filter.mpr
    ⟨mem_fourDigitStates.mpr (pull p).property.1, by
      rw [hperiod, hpull]
      exact short_pair_period f hfi hfs _ (by omega) (by have := p.2.isLt; omega)⟩⟩
  have hbij : Bijective g := by
    constructor
    · intro p p' h
      have h' := congrArg (fun x : stableStates B => (e x).val)
        (Subtype.ext (congrArg (fun x : S => x.val) h) : pull p = pull p')
      rw [hpull, hpull] at h'
      have hp := p.2.isLt
      have hp' := p'.2.isLt
      obtain ⟨h₁, h₂⟩ := eq_of_short_pair_eq f hfi (by omega) (by omega) (by omega) (by omega) h'
      exact Prod.ext h₁ (Fin.ext (by omega))
    · intro x
      obtain ⟨hx, hxper⟩ := Finset.mem_filter.mp x.property
      have hpx : x.val ∈ periodicPts (kaprekarFourDigitStep B) :=
        minimalPeriod_pos_iff_mem_periodicPts.mp (hxper.symm ▸ hq)
      let d : stableStates B := ⟨x.val, kaprekar_periodic_state_strict_odd hB hB3 hx hpx⟩
      obtain ⟨C, C', hne, hCC'⟩ := Finset.card_eq_two.mp (e d).property.1
      obtain ⟨y, hy, hy'⟩ := (e d).property.2 C (by rw [hCC']; simp)
      obtain ⟨z, hz, hz'⟩ := (e d).property.2 C' (by rw [hCC']; simp)
      obtain ⟨i, hi⟩ := classAt_covers hB rfl h2 hfi hy
      obtain ⟨j, hj⟩ := classAt_covers hB rfl h2 hfi hz
      have hCy : C = f i := hy'.trans hi.symm
      have hCz : C' = f j := hz'.trans hj.symm
      have hpair : (e d).val = {f i, f j} := by rw [hCC', hCy, hCz]
      have hij : i ≠ j := by
        intro h
        apply hne
        rw [hCy, hCz, h]
      have hh := hperiod d
      change minimalPeriod (kaprekarFourDigitStep B) x.val = _ at hh
      rw [hxper, hpair] at hh
      obtain ⟨k, l, hl, hls, h⟩ := exists_short_orientation f hfs hij hh.symm
      let p : A := (k, ⟨l - 1, by omega⟩)
      have hraw' : raw p = (e d).val := by
        rw [hpair, h]
        change {f k, f (k + (l - 1 + 1 : ℕ))} = _
        rw [Nat.sub_add_cancel (by omega : 1 ≤ l)]
      have hd : pull p = d := e.injective (Subtype.ext ((hpull p).trans hraw'))
      exact ⟨p, Subtype.ext (congrArg (fun x : stableStates B => x.val) hd)⟩
  change S.card = q * ((q - 1) / 2)
  rw [← Fintype.card_coe S, ← Fintype.card_congr (Equiv.ofBijective g hbij),
    Fintype.card_prod, ZMod.card, Fintype.card_fin]

end MetaMathlibExt
