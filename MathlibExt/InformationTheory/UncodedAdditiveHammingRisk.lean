/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! # Hamming risk of decoding a uniform word after additive binary noise -/

namespace InformationTheory

open scoped BigOperators

private abbrev Word (n : ℕ) := Fin n → Bool

private def shift {n : ℕ} (z x : Word n) : Word n :=
  fun i => Bool.xor (x i) (z i)

private theorem shift_twice {n : ℕ} (z x : Word n) : shift z (shift z x) = x := by
  funext i
  change Bool.xor (Bool.xor (x i) (z i)) (z i) = x i
  cases x i <;> cases z i <;> rfl

private def shiftEquiv {n : ℕ} (z : Word n) : Word n ≃ Word n where
  toFun := shift z
  invFun := shift z
  left_inv := shift_twice z
  right_inv := shift_twice z

-- Relabel the uniform source sum by the received word, without changing the noise word.
private theorem sum_by_received {n : ℕ} (F : Word n → Word n → Word n → ℝ) :
    (∑ z, ∑ x, F z (shift z x) x) = ∑ y, ∑ z, F z y (shift z y) := by
  classical
  calc
    _ = ∑ z, ∑ y, F z y (shift z y) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      apply Fintype.sum_equiv (shiftEquiv z)
      intro x
      change F z (shift z x) x = F z (shift z x) (shift z (shift z x))
      rw [shift_twice]
    _ = _ := Finset.sum_comm

private theorem bit_risk {n : ℕ} (v : Word n → ℝ) (hv : ∑ z, v z = 1)
    (i : Fin n) (a b : Bool) :
    let p := ∑ z : Word n, if z i = true then v z else 0
    (∑ z : Word n, v z * (if a = Bool.xor b (z i) then (0 : ℝ) else 1)) =
      if a = b then p else 1 - p := by
  intro p
  have term (z : Word n) :
      v z * (if a = Bool.xor b (z i) then (0 : ℝ) else 1) =
        if a = b then (if z i = true then v z else 0)
        else v z - (if z i = true then v z else 0) := by
    cases a <;> cases b <;> cases z i <;> simp
  simp_rw [term]
  by_cases hab : a = b
  · simp [hab, p]
  · simp [hab, p, Finset.sum_sub_distrib, hv]

private theorem bit_regret (p : ℝ) (a b : Bool) :
    (if a = b then p else 1 - p) =
      min p (1 - p) +
        (if a = (if (1 / 2 : ℝ) < p then !b else b) then 0 else |1 - 2 * p|) := by
  by_cases h : (1 / 2 : ℝ) < p
  · have hm : 1 - p ≤ p := by linarith
    have ha : 1 - 2 * p ≤ 0 := by linarith
    rw [ite_eq_left h,min_eq_right hm,abs_of_nonpos ha]
    cases a <;> cases b <;> norm_num <;> ring
  · have hm : p ≤ 1 - p := by linarith
    have ha : 0 ≤ 1 - 2 * p := by linarith
    rw [ite_eq_right h,min_eq_left hm,abs_of_nonneg ha]
    cases a <;> cases b <;> norm_num <;> ring

/-- **Exact total Hamming risk of an uncoded uniform word under additive binary noise.**
A uniform `n`-bit word `x` is transmitted unchanged, independently of a noise word `z` with law
`ν`; the noise coordinates may depend on each other. The receiver sees `y`, the coordinatewise XOR
of `x` and `z`. Let `p i` be the probability that `z i` is `true`. The risk `R f` of a decoder `f`,
which maps the whole received word to an estimate, is the expected total Hamming distance between
`f y` and `x` (the number of wrong coordinates, not divided by `n`). Let `best` be the rule that
flips received bit `i` when `p i > 1/2` and keeps it otherwise. Then:
* for every decoder `f`, `R f` equals `∑ i, min (p i) (1 - p i)` plus the average, over the `2 ^ n`
  received words `y`, of the sum of `|1 - 2 * p i|` over the coordinates `i` with
  `f y i ≠ best y i`;
* `R best = ∑ i, min (p i) (1 - p i)`, and `R best ≤ R f` for every decoder `f`;
* `R f = R best` if and only if `f y i = best y i` for every received word `y` and every coordinate
  `i` with `p i ≠ 1/2`; at a coordinate with `p i = 1/2`, `f` may use the whole received word.

In particular, if every `p i` equals some `δ ≤ 1/2` (as for a binary symmetric channel with
crossover probability `δ`), the minimum is `n * δ`, that is `δ` per bit when `n > 0`; when `n = 0`
every risk is `0`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §26.4, pp. 520–521, Figure 26.2, discusses direct transmission of fair
bits over a binary symmetric channel. The exact finite-block risk and all optimal decoders
for arbitrary independent-of-input additive noise are derived here. The encoder stays fixed.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uncoded_additive_hamming_risk {n : ℕ} (ν : PMF (Fin n → Bool)) :
    let C : ℝ := 2 ^ n
    let p := fun i : Fin n =>
      ∑ z : Fin n → Bool, if z i = true then (ν z).toReal else 0
    let best := fun (y : Fin n → Bool) (i : Fin n) =>
      if (1 / 2 : ℝ) < p i then !(y i) else y i
    let R := fun (f : (Fin n → Bool) → Fin n → Bool) =>
      (∑ z : Fin n → Bool, ∑ x : Fin n → Bool, (ν z).toReal *
        ∑ i, if f (fun j => Bool.xor (x j) (z j)) i = x i then (0 : ℝ) else 1) / C
    let B := ∑ i, min (p i) (1 - p i)
    let G := fun (f : (Fin n → Bool) → Fin n → Bool) (y : Fin n → Bool) (i : Fin n) =>
      if f y i = best y i then (0 : ℝ) else |1 - 2 * p i|
    (∀ f, R f = B + (∑ y : Fin n → Bool, ∑ i, G f y i) / C) ∧
      R best = B ∧ (∀ f, R best ≤ R f) ∧
      ∀ f, R f = R best ↔ ∀ y i, p i ≠ 1 / 2 → f y i = best y i := by
  classical
  intro C p best R B G
  have hC : 0 < C := by dsimp only [C]; positivity
  have hcard : (Fintype.card (Word n) : ℝ) = C := by
    simp [Word, C]
  have hprob : ∑ z : Word n, (ν z).toReal = 1 := by
    have hz := ν.tsum_coe
    rw [tsum_fintype] at hz
    rw [← ENNReal.toReal_sum (fun z _ => ν.apply_ne_top z), hz, ENNReal.toReal_one]
  have row (f : Word n → Word n) (y : Word n) :
      (∑ z : Word n, (ν z).toReal *
        ∑ i, if f y i = shift z y i then (0 : ℝ) else 1) = B + ∑ i, G f y i := by
    calc
      _ = ∑ z : Word n, ∑ i,
          (ν z).toReal * (if f y i = shift z y i then (0 : ℝ) else 1) := by
        simp_rw [Finset.mul_sum]
      _ = ∑ i, ∑ z : Word n,
          (ν z).toReal * (if f y i = shift z y i then (0 : ℝ) else 1) := Finset.sum_comm
      _ = ∑ i, (min (p i) (1 - p i) + G f y i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact (bit_risk (fun z => (ν z).toReal) hprob i (f y i) (y i)).trans
          (bit_regret (p i) (f y i) (y i))
      _ = _ := Finset.sum_add_distrib
  have decomp (f : Word n → Word n) : R f = B + (∑ y : Word n, ∑ i, G f y i) / C := by
    have hreindex := sum_by_received (n := n) (fun z y x =>
      (ν z).toReal * ∑ i, if f y i = x i then (0 : ℝ) else 1)
    calc
      R f = (∑ y : Word n, ∑ z : Word n, (ν z).toReal *
          ∑ i, if f y i = shift z y i then (0 : ℝ) else 1) / C :=
        congrArg (fun r : ℝ => r / C) hreindex
      _ = (C * B + ∑ y : Word n, ∑ i, G f y i) / C := by
        simp_rw [row]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      _ = _ := by field_simp [hC.ne']
  have hb : R best = B := by simpa [G] using decomp best
  have hg (f : Word n → Word n) (y : Word n) (i : Fin n) : 0 ≤ G f y i := by
    dsimp only [G]
    split <;> positivity
  have hrow (f : Word n → Word n) (y : Word n) : 0 ≤ ∑ i, G f y i :=
    Finset.sum_nonneg fun i _ => hg f y i
  refine ⟨decomp, hb, ?_, ?_⟩
  · intro f
    rw [hb, decomp]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun y _ => hrow f y) hC.le)
  · intro f
    constructor
    · intro he y i hnt
      have hdiv : (∑ a : Word n, ∑ j, G f a j) / C = 0 := by
        linarith [decomp f, hb]
      have hz := (div_eq_zero_iff.mp hdiv).resolve_right hC.ne'
      have hzy := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hrow f a)).mp hz
        y (Finset.mem_univ _)
      have hzi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hg f y j)).mp hzy
        i (Finset.mem_univ _)
      by_contra hn
      have hnz : 1 - 2 * p i ≠ 0 := by
        intro h
        apply hnt
        linarith
      have : |1 - 2 * p i| = 0 := by simpa [G, hn] using hzi
      exact (abs_pos.mpr hnz).ne' this
    · intro hall
      have hz (y : Word n) (i : Fin n) : G f y i = 0 := by
        by_cases h : p i = 1 / 2
        · dsimp only [G]
          split <;> norm_num [h]
        · simp [G, hall y i h]
      rw [decomp, hb]
      simp [hz]

end InformationTheory
