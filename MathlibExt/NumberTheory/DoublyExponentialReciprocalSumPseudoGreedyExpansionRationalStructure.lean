/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Int.ModEq
public import MathlibExt.NumberTheory.DoublyExponentialReciprocalSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational structure of pseudo-greedy expansions

For positive natural numbers `p` and `q`, integer remainder numerators and centered gap
numerators describe the pseudo-greedy expansion of `p / q`. Their recurrences give a
geometric bound, and a bound for the remainder times the expansion term gives the
product bound.

## Main results

* `MetaMathlibExt.pseudoGreedyExpansion_rational_structure` constructs these numerators
  and proves their identities, congruences, inequalities, and both asymptotic bounds.

## References

* Junnosuke Koizumi, *Irrationality of the Reciprocal Sum of Doubly
  Exponential Sequences*, INTEGERS 26 (2026), Article A28 (arXiv:2504.05933).
-/

open Filter Topology

namespace MetaMathlibExt

@[expose] public section

/-- **Structure of the pseudo-greedy expansion of a rational.** Let $p$ and $q$ be positive
integers, let $r = p/q$, and let $(x_n)$, $(a_n)$ and $(\varepsilon_n)$ be the remainder
sequence, the pseudo-greedy expansion and the gap sequence of $r$. Put
$d_n = q a_0 a_1 \cdots a_{n-1}$ (so $d_0 = q$). Then there are positive integers $c_n$ and
integers $e_n$ ($n \ge 0$) such that for every $n$ we have $x_n = c_n / d_n$,
$\varepsilon_n = e_n / c_n$, $e_n \equiv d_n \pmod{c_n}$, $-c_n/2 \le e_n < c_n/2$,
$a_n = (d_n - e_n)/c_n + 1$, $c_{n+1} = c_n - e_n$ and $d_{n+1} = d_n a_n$. Moreover, as
$n \to \infty$, $c_n = O(a_0 \cdots a_{n-1} / a_n)$ and $c_n = O(1.5^n)$.

Source: Junnosuke Koizumi, *Irrationality of the Reciprocal Sum of Doubly Exponential
Sequences*, INTEGERS 26 (2026), Article A28, Lemma 4 (`integers-2026-A28-lem-4`). -/
public theorem pseudoGreedyExpansion_rational_structure {p q : ℕ} (hp : 0 < p)
    (hq : 0 < q) :
    let r : ℝ := p / q
    let a : ℕ → ℤ := pseudoGreedyExpansion r
    let d : ℕ → ℤ := fun n => q * ∏ k ∈ Finset.range n, a k
    ∃ (c : ℕ → ℕ) (e : ℕ → ℤ),
      (∀ n, 0 < c n ∧ pseudoGreedyRemainder r n = (c n : ℝ) / d n ∧
        pseudoGreedyGap r n = (e n : ℝ) / c n) ∧
      (∀ n, e n ≡ d n [ZMOD c n] ∧ -(c n : ℝ) / 2 ≤ e n ∧ (e n : ℝ) < c n / 2 ∧
        (a n : ℝ) = (d n - e n : ℝ) / c n + 1 ∧ (c (n + 1) : ℤ) = c n - e n ∧
        d (n + 1) = d n * a n) ∧
      (fun n => (c n : ℝ)) =O[atTop] (fun n => (∏ k ∈ Finset.range n, (a k : ℝ)) / a n) ∧
      (fun n => (c n : ℝ)) =O[atTop] (fun n => (1.5 : ℝ) ^ n) := by
  let r : ℝ := p / q
  let a : ℕ → ℤ := pseudoGreedyExpansion r
  let d : ℕ → ℤ := fun n => q * ∏ k ∈ Finset.range n, a k
  have hr : 0 < r := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq)
  have ha (n) : 0 < (a n : ℝ) := by
    exact_mod_cast pseudoGreedyExpansion_pos hr n
  have hx (n) : 0 < pseudoGreedyRemainder r n := by
    induction n with
    | zero => exact hr
    | succ n ih =>
      rw [pseudoGreedyRemainder_succ, sub_pos, one_div]
      apply inv_lt_of_inv_lt₀ ih
      unfold pseudoGreedyExpansion
      linarith [Int.lt_floor_add_one ((pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2)]
  have hxr (n) : pseudoGreedyRemainder r n ≤ r := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [pseudoGreedyRemainder_succ]
      exact (sub_le_self _ (one_div_pos.mpr (ha n)).le).trans ih
  have hxa (n) : pseudoGreedyRemainder r n * (a n : ℝ) ≤ 1 + 2 * r := by
    have hu : (a n : ℝ) ≤ (pseudoGreedyRemainder r n)⁻¹ + 2 := by
      exact (Int.floor_le ((pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2)).trans
        (by linarith)
    calc
      _ ≤ pseudoGreedyRemainder r n * ((pseudoGreedyRemainder r n)⁻¹ + 2) :=
        mul_le_mul_of_nonneg_left hu (hx n).le
      _ ≤ 1 + 2 * r := by
        rw [mul_add, mul_inv_cancel₀ (hx n).ne']
        linarith [hxr n]
  have hd (n) : 0 < (d n : ℝ) := by
    simp only [d, Int.cast_mul, Int.cast_natCast, Int.cast_prod]
    exact mul_pos (by exact_mod_cast hq) (Finset.prod_pos fun k _ => ha k)
  have hdstep (n) : d (n + 1) = d n * a n := by
    dsimp only [d]
    rw [Finset.prod_range_succ]
    ring
  let C : ℕ → ℤ := fun n => Nat.rec (p : ℤ) (fun k t => t * a k - d k) n
  have hCstep (n) : C (n + 1) = C n * a n - d n := rfl
  have hrep (n) : pseudoGreedyRemainder r n = (Int.cast (C n) : ℝ) / d n := by
    induction n with
    | zero => simp [pseudoGreedyRemainder, C, d, r]
    | succ n ih =>
      rw [pseudoGreedyRemainder_succ, ih, hCstep, hdstep]
      push_cast
      change (Int.cast (C n) : ℝ) / d n - 1 / (a n : ℝ) =
        ((Int.cast (C n) : ℝ) * a n - d n) / ((d n : ℝ) * a n)
      field_simp [(hd n).ne', (ha n).ne']
  have hC (n) : 0 < C n := by
    have hpos := hx n
    rw [hrep n] at hpos
    exact_mod_cast (div_pos_iff_of_pos_right (hd n)).mp hpos
  let c : ℕ → ℕ := fun n => (C n).toNat
  have hcZ (n) : (c n : ℤ) = C n := Int.toNat_of_nonneg (hC n).le
  have hcR (n) : (c n : ℝ) = (Int.cast (C n) : ℝ) := by
    exact_mod_cast hcZ n
  have hc (n) : 0 < c n := by
    exact_mod_cast (hcZ n).symm ▸ hC n
  have hcpos (n) : 0 < (c n : ℝ) := by exact_mod_cast hc n
  let e : ℕ → ℤ := fun n => d n - (c n : ℤ) * (a n - 1)
  have hgap (n) : pseudoGreedyGap r n = (e n : ℝ) / c n := by
    rw [pseudoGreedyGap, hrep, inv_div, ← hcR]
    change (d n : ℝ) / c n + 1 - (a n : ℝ) =
      ((d n - (c n : ℤ) * (a n - 1) : ℤ) : ℝ) / c n
    push_cast
    field_simp [(hcpos n).ne']
    ring
  have hbounds (n) : -(c n : ℝ) / 2 ≤ (e n : ℝ) ∧ (e n : ℝ) < c n / 2 := by
    have hl := Int.floor_le ((pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2)
    have hu := Int.lt_floor_add_one ((pseudoGreedyRemainder r n)⁻¹ + 1 + 1 / 2)
    have hg : -(1 / 2 : ℝ) ≤ pseudoGreedyGap r n ∧
        pseudoGreedyGap r n < 1 / 2 := by
      unfold pseudoGreedyGap pseudoGreedyExpansion
      constructor <;> linarith
    rw [hgap] at hg
    have hl' := (le_div_iff₀ (hcpos n)).mp hg.1
    have hu' := (div_lt_iff₀ (hcpos n)).mp hg.2
    constructor <;> linarith
  have hcstep (n) : (c (n + 1) : ℤ) = c n - e n := by
    rw [hcZ (n + 1), hCstep, ← hcZ n]
    dsimp only [e]
    ring
  have hgeom (n) : (c n : ℝ) ≤ (p : ℝ) * (1.5 : ℝ) ^ n := by
    induction n with
    | zero => simp [c, C]
    | succ n ih =>
      have hs : (c (n + 1) : ℝ) = c n - e n := by exact_mod_cast hcstep n
      rw [hs, pow_succ]
      have hb := (hbounds n).1
      nlinarith
  have hprod (n) : (c n : ℝ) ≤ (q : ℝ) * (1 + 2 * r) *
      ((∏ k ∈ Finset.range n, (a k : ℝ)) / a n) := by
    have hmul : (c n : ℝ) = pseudoGreedyRemainder r n * d n := by
      rw [hrep, ← hcR, div_mul_cancel₀ _ (hd n).ne']
    have hb := mul_le_mul_of_nonneg_right (hxa n) (hd n).le
    have hcb : (c n : ℝ) * (a n : ℝ) ≤ (1 + 2 * r) * (d n : ℝ) := by
      rw [hmul]
      nlinarith [hb]
    rw [← mul_div_assoc, le_div_iff₀ (ha n)]
    simpa only [d, Int.cast_mul, Int.cast_natCast, Int.cast_prod, mul_assoc,
      mul_comm, mul_left_comm] using hcb
  refine ⟨c, e, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨hc n, by rw [hrep, hcR], hgap n⟩
  · intro n
    refine ⟨?_, (hbounds n).1, (hbounds n).2, ?_, hcstep n, hdstep n⟩
    · apply Int.modEq_iff_dvd.mpr
      refine ⟨a n - 1, ?_⟩
      dsimp only [e]
      ring
    · change (a n : ℝ) = ((d n : ℝ) - (e n : ℝ)) / c n + 1
      dsimp only [e]
      push_cast
      field_simp [(hcpos n).ne']
      ring
  · change (fun n => (c n : ℝ)) =O[atTop]
      (fun n => (∏ k ∈ Finset.range n, (a k : ℝ)) / a n)
    apply Asymptotics.IsBigO.of_bound ((q : ℝ) * (1 + 2 * r))
    apply Filter.Eventually.of_forall
    intro n
    have hnonneg : 0 ≤ (∏ k ∈ Finset.range n, (a k : ℝ)) / a n :=
      div_nonneg (Finset.prod_nonneg fun k _ => (ha k).le) (ha n).le
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hcpos n).le,
      abs_of_nonneg hnonneg] using hprod n
  · apply Asymptotics.IsBigO.of_bound (p : ℝ)
    apply Filter.Eventually.of_forall
    intro n
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hcpos n).le,
      abs_of_nonneg (by positivity : 0 ≤ (1.5 : ℝ) ^ n)] using hgeom n

end

end MetaMathlibExt
