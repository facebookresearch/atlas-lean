/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.KnapsackProfitDP
public import CSLibExt.Algorithms.Lean.Approximation.KnapsackScaling
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fully polynomial-time approximation scheme for zero-one knapsack

This module verifies the knapsack FPTAS of Williamson and Shmoys (Algorithm 3.2, Theorem 3.5)
for the items, `Feasible` and `totalValue` of the verified capacity-indexed program in
`CSLibExt.Algorithms.Lean.DynamicProgramming.Knapsack`.

## The algorithm

The input is a list of items with natural weights $w_i$ and values $v_i$, a capacity $W$ and an
accuracy $\varepsilon > 0$, a rational number given by its numerator $a$ and denominator $b$ in
lowest terms (for $\varepsilon > 0$ the numerator is the natural number `ε.num.toNat`). `approx`
runs on the word RAM of `ProfitDP`:
1. it loads the list into the weight and value arrays (`loadItems`);
2. it computes the largest value $M$ of an item that fits alone, $w_i \le W$ (`maxFit`), and
   returns the empty set if $M = 0$;
3. it computes $c = n b$ and $d = a M$ and writes the rounded profits
   $p'_i = \lfloor v_i c / d \rfloor = \lfloor n v_i / (\varepsilon M) \rfloor$ of the items that
   fit alone, and $0$ for the others, into a profit array (`roundAll`, `scaledProfit_eq_floor`);
4. it runs the verified profit-indexed program `ProfitDP.solveCore` on that array. That program
   produces the rounded-optimal feasible set itself; nothing about the rounded optimum is
   assumed.

## Results

* `scaledProfit_error`: for $\varepsilon > 0$, $n > 0$, $M > 0$ and an item that fits alone
  ($w_i \le W$), with $\mu = \varepsilon M / n$, $\mu p'_i \le v_i < \mu (p'_i + 1)$. An item
  that does not fit has $p'_i = 0$, and the upper bound can fail for it.
* `fitMax_le_optVal`: $M \le \mathrm{OPT}$.
* `approx_correct`: for $\varepsilon > 0$, the output is feasible, its reported value is its
  true value, and $(1 - \varepsilon) v(T) \le v(S)$ for every feasible $T$; `approx_optVal`
  states it as $(1 - \varepsilon)\,\mathrm{OPT} \le v(S)$. The additive step is
  `optVal_le_add_of_scaledOpt` of `KnapsackScaling`, applied to the values scaled by $n b$ with
  the integer divisor $a M$.
* `sum_scaledProfit_le`: for $\varepsilon > 0$ and $M > 0$, the rounded profit sum
  $P' = \sum_i p'_i$ satisfies the two bounds $P' \le n \lfloor n b / a \rfloor$ and
  $P' \le n^2 / \varepsilon$.
* `approx_time_le_profit`: for every $\varepsilon$, at most $14 (n + 1)(P' + 1) + 41 n + 9$
  word-RAM instructions; `approx_time_le`: for $\varepsilon > 0$, hence at most
  $14 (n + 1)(n^2 / \varepsilon + 1) + 41 n + 9$; and `approx_time_le_cubic`: at most
  $106 n^3 / \varepsilon + 1$ for $0 < \varepsilon \le 1$, that is $O(n^3 / \varepsilon)$.
* `encodeInput` is a binary encoding of the input with individually framed items, decoded given
  the end of the input, with the codecs of `MathlibExt.Computability.BinaryNatEncoding`: the pair
  $(|a|, b)$ of the absolute value of the numerator and the denominator (for $\varepsilon > 0$
  this is $(a, b)$), then the capacity, then the list of (weight, value) pairs, each framed, with
  neither a count nor a terminator. `decode_encodeInput` reads a complete encoding back. The
  encoding is not self-delimiting: for the same $\varepsilon$ and $W$, the encoding with no items
  is a strict prefix of the encoding with one item. The capacity-and-items component is the
  encoding `bitEncode (W, items.map fun i => (i.weight, i.value))` of the instance alone.
  `length_encodeInput` gives its length $L$.
* `approx_operands_lt`: for $\varepsilon > 0$, the item weights and values, the capacity, $a$,
  $b$, $M$, $c$, $d$ and every rounding product $v_i c$ are below $2^L$, and so is
  `ProfitDP.wordBound` of the rounded profits.
* `approx_run_width_lt`: for $\varepsilon > 0$, every intermediate maximum of `maxFit` is below
  $2^L$, and the run of `ProfitDP.solveCore` on the loaded arrays and the rounded profit array is
  `RunWithin` $2^L - 1$ (from `ProfitDP.solveCore_run_bounds`): every index into an array and
  every value it stores, reads, compares or computes is below $2^L$. With the rounding products
  and quotients of `approx_operands_lt`, words of $L$ bits suffice for the whole run of `approx`,
  in the memory model of separately indexed arrays of `ProfitDP`. For $0 < \varepsilon \le 1$,
  `approx_time_le_length` bounds the number of instructions by $106 L^3 / \varepsilon + 1$:
  polynomial in the input length and in $1 / \varepsilon$.

The cost unit is the word-RAM instruction of `ProfitDP`; no bit-level machine is modelled.
Rounding scales the profits only; the weights and the capacity are unchanged, so the
capacity-indexed program would cost the same $n(W + 1) + n$ on the rounded instance.

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, Section 3.1, Algorithm 3.2 and Theorem 3.5.
* V. V. Vazirani, *Approximation Algorithms*, Springer, 2001, Section 8.2.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.TimeM.Knapsack.FPTAS

open ProfitDP

/-! ### Specification -/

/-- **Largest fitting value among the first $k$ items.** -/
def fitMaxN (W : Nat) (items : List Item) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      if itemWeight items k ≤ W then max (fitMaxN W items k) (itemValue items k)
      else fitMaxN W items k

/-- **Largest value of an item that fits.** The largest value $v_i$ of an item with
$w_i \le W$, and $0$ if there is none. -/
def fitMax (W : Nat) (items : List Item) : Nat := fitMaxN W items items.length

/-- **Rounded profit.** An item of weight greater than $W$ gets zero. For a fitting item of value
$v$, divide `v * (n * ε.den)` by `ε.num.toNat * M` in the naturals; division by zero returns zero.
For $\varepsilon = a/b > 0$ and $M > 0$, the result is $\lfloor v n b/(a M)\rfloor$. -/
def scaledProfit (ε : ℚ) (n W M : Nat) (x : Item) : Nat :=
  if x.weight ≤ W then x.value * (n * ε.den) / (ε.num.toNat * M) else 0

/-- The rounded profit of the item at position $k$. -/
def roundedAt (ε : ℚ) (items : List Item) (W : Nat) (k : Nat) : Nat :=
  scaledProfit ε items.length W (fitMax W items) (items.getD k ⟨0, 0⟩)

/-! ### The word-RAM implementation -/

/-- **Largest fitting value.** For each item: read its weight and value, compare the weight with
$W$, take a conditional maximum (two instructions) and one loop-control instruction. -/
def maxFit (ws vs : Array Nat) (W : Nat) : Nat → TimeM Nat Nat
  | 0 => pure 0
  | k + 1 => do
      let m ← maxFit ws vs W k
      let w ← rd ws k 0
      let v ← rd vs k 0
      let f ← op (decide (w ≤ W))
      let m ← op2 (if f then max m v else m)
      TimeM.tick 1
      pure m

/-- **Rounding one value.** Compare the weight $w$ with $W$; if the item fits, multiply its value
by $c$ and divide by $d$, otherwise produce $0$. -/
def roundOne (w W v c d : Nat) : TimeM Nat Nat := do
  let f ← op (decide (w ≤ W))
  if f then do
    let y ← op (v * c)
    op (y / d)
  else op 0

theorem roundOne_ret (w W v c d : Nat) :
    (roundOne w W v c d).ret = if w ≤ W then v * c / d else 0 := by
  by_cases h : w ≤ W <;> simp [roundOne, h]

theorem roundOne_time_le (w W v c d : Nat) : (roundOne w W v c d).time ≤ 3 := by
  by_cases h : w ≤ W <;> simp [roundOne, h]

/-- **Rounding.** For each item: read its weight and value, round the value with `roundOne`,
write the result, and one loop-control instruction. -/
def roundAll (ws vs : Array Nat) (W c d : Nat) : Nat → TimeM Nat (Array Nat)
  | 0 => pure #[]
  | k + 1 => do
      let ps ← roundAll ws vs W c d k
      let w ← rd ws k 0
      let v ← rd vs k 0
      let x ← roundOne w W v c d
      let ps ← wr ps x
      TimeM.tick 1
      pure ps

/-- **Rounding and solving.** For $M > 0$: compute $c = n b$ and $d = a M$, write the rounded
profits into an array, and run `ProfitDP.solveCore` on them. -/
def roundAndSolve (ε : ℚ) (items : List Item) (capacity : Nat) (ws vs : Array Nat) (M : Nat)
    (hn : ws.size = items.length) : TimeM Nat (Result items) := do
  let c ← op (ws.size * ε.den)
  let d ← op (ε.num.toNat * M)
  let ps ← roundAll ws vs capacity c d ws.size
  solveCore items ws ps vs capacity hn

/-- **Knapsack FPTAS.** Load the items and compute the largest fitting value $M$. If $M = 0$,
return the empty set, a constant output (the empty list and the value $0$). Otherwise compute
$c = n b$ and $d = a M$, write the rounded profits into an array, and return the list emitted by
the profit-indexed program `ProfitDP.solveCore` on those profits, with its true value. -/
def approx (ε : ℚ) (items : List Item) (capacity : Nat) : TimeM Nat (Result items) := do
  let a ← loadChecked items
  let M ← maxFit a.1.1 a.1.2 capacity a.1.1.size
  let z ← op (decide (M = 0))
  if z then
    pure { chosen := ∅, value := 0 }
  else
    roundAndSolve ε items capacity a.1.1 a.1.2 M a.2

/-! ### The largest fitting value -/

theorem maxFit_ret (items : List Item) (ws vs : Array Nat) (W : Nat)
    (hws : ∀ k, ws[k]?.getD 0 = itemWeight items k)
    (hvs : ∀ k, vs[k]?.getD 0 = itemValue items k) :
    ∀ k, (maxFit ws vs W k).ret = fitMaxN W items k
  | 0 => rfl
  | k + 1 => by
      simp only [maxFit, TimeM.ret_bind, rd_ret, op_ret, op2_ret, TimeM.ret_pure,
        maxFit_ret items ws vs W hws hvs k, hws, hvs, fitMaxN]
      by_cases h : itemWeight items k ≤ W <;> simp [h]

theorem maxFit_time (ws vs : Array Nat) (W : Nat) : ∀ k, (maxFit ws vs W k).time = 6 * k
  | 0 => rfl
  | k + 1 => by
      simp only [maxFit, TimeM.time_bind, rd_time, op_time, op2_time, TimeM.time_tick,
        TimeM.time_pure, maxFit_time ws vs W k]
      omega

theorem value_le_fitMaxN (W : Nat) (items : List Item) :
    ∀ k i, i < k → itemWeight items i ≤ W → itemValue items i ≤ fitMaxN W items k
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, i, hi, hw => by
      have ih := value_le_fitMaxN W items k i
      simp only [fitMaxN]
      rcases Nat.lt_or_ge i k with hlt | hge
      · have := ih hlt hw
        split <;> omega
      · have : i = k := by omega
        subst this
        simp [hw]

theorem fitMaxN_attained (W : Nat) (items : List Item) :
    ∀ k, fitMaxN W items k = 0 ∨
      ∃ i < k, itemWeight items i ≤ W ∧ itemValue items i = fitMaxN W items k
  | 0 => Or.inl rfl
  | k + 1 => by
      rcases fitMaxN_attained W items k with h | ⟨i, hi, hiw, hiv⟩
      · simp only [fitMaxN]
        split
        · rename_i hk
          exact Or.inr ⟨k, by omega, hk, by omega⟩
        · exact Or.inl h
      · simp only [fitMaxN]
        split
        · rename_i hk
          by_cases hle : fitMaxN W items k ≤ itemValue items k
          · exact Or.inr ⟨k, by omega, hk, by omega⟩
          · exact Or.inr ⟨i, by omega, hiw, by omega⟩
        · exact Or.inr ⟨i, by omega, hiw, hiv⟩

/-- Every item that fits alone has value at most `fitMax`. -/
theorem value_le_fitMax (W : Nat) (items : List Item) (i : Fin items.length)
    (hw : (items.get i).weight ≤ W) : (items.get i).value ≤ fitMax W items := by
  have := value_le_fitMaxN W items items.length i.val i.isLt (by rwa [itemWeight_eq items i.isLt])
  rwa [itemValue_eq items i.isLt] at this

/-- A positive `fitMax` is the value of an item, given by its original index, that fits
alone. -/
theorem fitMax_attained_index (W : Nat) (items : List Item) (h : fitMax W items ≠ 0) :
    ∃ j : Fin items.length, (items.get j).weight ≤ W ∧ (items.get j).value = fitMax W items := by
  rcases fitMaxN_attained W items items.length with h0 | ⟨i, hi, hiw, hiv⟩
  · exact absurd h0 h
  · refine ⟨⟨i, hi⟩, ?_, ?_⟩
    · rwa [← itemWeight_eq items hi]
    · rw [← itemValue_eq items hi]; exact hiv

/-- Each item of a feasible selection fits alone. -/
theorem weight_le_of_feasible {items : List Item} {W : Nat}
    {chosen : Finset (Fin items.length)} (h : Feasible items W chosen)
    {i : Fin items.length} (hi : i ∈ chosen) : (items.get i).weight ≤ W :=
  le_trans (Finset.single_le_sum (f := fun j => (items.get j).weight)
    (fun _ _ => Nat.zero_le _) hi) h

/-- **The largest fitting value is at most the optimum.** -/
theorem fitMax_le_optVal (items : List Item) (W : Nat) :
    fitMax W items ≤
      optVal (fun i => (items.get i).weight) (fun i => (items.get i).value) W := by
  by_cases h : fitMax W items = 0
  · rw [h]; exact Nat.zero_le _
  · obtain ⟨j, hjw, hjv⟩ := fitMax_attained_index W items h
    have := le_optVal (fun i => (items.get i).weight) (fun i => (items.get i).value) W
      (T := {j}) (by simpa using hjw)
    rw [← hjv]
    simpa using this

/-! ### Rounding -/

private theorem num_toNat_pos {ε : ℚ} (hε : 0 < ε) : 0 < ε.num.toNat := by
  have := Rat.num_pos.mpr hε
  omega

private theorem num_toNat_div_den {ε : ℚ} (hε : 0 < ε) :
    (ε.num.toNat : ℚ) / ε.den = ε := by
  have h : ((ε.num.toNat : ℤ) : ℚ) = (ε.num : ℚ) := by
    rw [Int.toNat_of_nonneg (Rat.num_pos.mpr hε).le]
  rw [show ((ε.num.toNat : ℕ) : ℚ) = ((ε.num.toNat : ℤ) : ℚ) by norm_cast, h]
  exact Rat.num_div_den ε

private theorem cast_scaled_eq (v n A B M : Nat) (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) :
    ((v * (n * B) : ℕ) : ℚ) / ((A * M : ℕ) : ℚ) = ((n * v : ℕ) : ℚ) / ((A : ℚ) / B * M) := by
  have : (0 : ℚ) < A := by exact_mod_cast hA
  have : (0 : ℚ) < B := by exact_mod_cast hB
  have : (0 : ℚ) < M := by exact_mod_cast hM
  push_cast
  field_simp

/-- **Exact rational rounding.** For $0 < \varepsilon$, $M > 0$ and an item that fits alone,
the rounded profit is $\lfloor n v / (\varepsilon M) \rfloor$. -/
theorem scaledProfit_eq_floor {ε : ℚ} (hε : 0 < ε) (n W : Nat) {M : Nat} (hM : 0 < M)
    {x : Item} (hx : x.weight ≤ W) :
    scaledProfit ε n W M x = ⌊((n * x.value : ℕ) : ℚ) / (ε * M)⌋₊ := by
  simp only [scaledProfit, hx, ↓reduceIte]
  rw [← Nat.floor_div_eq_div (K := ℚ), cast_scaled_eq _ _ _ _ _ (num_toNat_pos hε) ε.den_pos hM,
    num_toNat_div_den hε]

/-- **Rounding error.** For $\varepsilon > 0$, $n > 0$ and $M > 0$, with
$\mu = \varepsilon M / n$, every item that fits alone ($w \le W$) satisfies
$\mu p'_i \le v_i < \mu (p'_i + 1)$. An item that does not fit gets $p'_i = 0$, for which the
upper bound can fail. -/
theorem scaledProfit_error {ε : ℚ} (hε : 0 < ε) {n : Nat} (hn : 0 < n) (W : Nat) {M : Nat}
    (hM : 0 < M) {x : Item} (hx : x.weight ≤ W) :
    ε * M / n * scaledProfit ε n W M x ≤ x.value ∧
      (x.value : ℚ) < ε * M / n * (scaledProfit ε n W M x + 1) := by
  rw [scaledProfit_eq_floor hε n W hM hx]
  have hμ : (0 : ℚ) < ε * M / n := by positivity
  have hnz : (n : ℚ) ≠ 0 := by positivity
  have hfl := Nat.floor_le (a := ((n * x.value : ℕ) : ℚ) / (ε * M)) (by positivity)
  have hlt := Nat.lt_floor_add_one (((n * x.value : ℕ) : ℚ) / (ε * M))
  have hval : ε * M / n * (((n * x.value : ℕ) : ℚ) / (ε * M)) = x.value := by
    push_cast
    field_simp
  constructor
  · calc ε * M / n * (⌊((n * x.value : ℕ) : ℚ) / (ε * M)⌋₊ : ℚ)
        ≤ ε * M / n * (((n * x.value : ℕ) : ℚ) / (ε * M)) :=
          mul_le_mul_of_nonneg_left hfl hμ.le
      _ = x.value := hval
  · calc (x.value : ℚ) = ε * M / n * (((n * x.value : ℕ) : ℚ) / (ε * M)) := hval.symm
      _ < ε * M / n * ((⌊((n * x.value : ℕ) : ℚ) / (ε * M)⌋₊ : ℚ) + 1) :=
          mul_lt_mul_of_pos_left hlt hμ

/-- **Bound on a rounded profit.** Let $M > 0$ and let $x$ be an item whose value is at most $M$ if
it fits alone (as for $M = $ `fitMax`). Then its rounded profit is at most
$\lfloor n b / a \rfloor$, with $a$ = `ε.num.toNat` and $b$ = `ε.den` (natural-number division;
for $\varepsilon \le 0$, $a = 0$ and both sides are $0$). The hypothesis on the value is needed:
a fitting item of value $2$ with $M = 1$ has rounded profit $2$ when $n = W = \varepsilon = 1$. -/
theorem scaledProfit_le {ε : ℚ} (n W : Nat) {M : Nat} (hM : 0 < M) (x : Item)
    (hxM : x.weight ≤ W → x.value ≤ M) :
    scaledProfit ε n W M x ≤ n * ε.den / ε.num.toNat := by
  unfold scaledProfit
  split
  · rename_i hx
    calc x.value * (n * ε.den) / (ε.num.toNat * M)
        ≤ M * (n * ε.den) / (ε.num.toNat * M) :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ (hxM hx))
      _ = n * ε.den / ε.num.toNat := by
          rw [Nat.mul_comm ε.num.toNat M, Nat.mul_div_mul_left _ _ hM]
  · exact Nat.zero_le _

theorem roundedAt_le {ε : ℚ} (items : List Item) (W : Nat) (hM : 0 < fitMax W items) (k : Nat) :
    roundedAt ε items W k ≤ items.length * ε.den / ε.num.toNat := by
  unfold roundedAt
  apply scaledProfit_le _ _ hM
  intro hw
  rcases Nat.lt_or_ge k items.length with hk | hk
  · have := value_le_fitMaxN W items items.length k hk (by simpa [itemWeight] using hw)
    simpa [itemValue, fitMax] using this
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]

/-- **Bound on the rounded profit sum.** For $0 < \varepsilon$ and $M = $ `fitMax` $> 0$, the
rounded profit sum $P' = \sum_i p'_i$ satisfies two bounds: $P' \le n \lfloor n b / a \rfloor$,
in natural numbers, and $P' \le n^2 / \varepsilon$, in rationals. -/
theorem sum_scaledProfit_le {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : Nat)
    (hM : 0 < fitMax W items) :
    profitTotal (roundedAt ε items W) items.length ≤
        items.length * (items.length * ε.den / ε.num.toNat) ∧
      (profitTotal (roundedAt ε items W) items.length : ℚ) ≤ (items.length : ℚ) ^ 2 / ε := by
  have h1 : profitTotal (roundedAt ε items W) items.length ≤
      items.length * (items.length * ε.den / ε.num.toNat) := by
    unfold profitTotal
    calc ∑ k ∈ Finset.range items.length, roundedAt ε items W k
        ≤ ∑ _k ∈ Finset.range items.length, items.length * ε.den / ε.num.toNat :=
          Finset.sum_le_sum fun k _ => roundedAt_le items W hM k
      _ = items.length * (items.length * ε.den / ε.num.toNat) := by simp
  refine ⟨h1, ?_⟩
  have ha := num_toNat_pos hε
  have hab := num_toNat_div_den hε
  calc (profitTotal (roundedAt ε items W) items.length : ℚ)
      ≤ ((items.length * (items.length * ε.den / ε.num.toNat) : ℕ) : ℚ) := by
        exact_mod_cast h1
    _ ≤ items.length * ((items.length * ε.den : ℕ) / (ε.num.toNat : ℚ)) := by
        push_cast
        have hcd := Nat.cast_div_le (α := ℚ) (m := items.length * ε.den) (n := ε.num.toNat)
        push_cast at hcd
        exact mul_le_mul_of_nonneg_left hcd (by positivity)
    _ = (items.length : ℚ) ^ 2 / ((ε.num.toNat : ℚ) / ε.den) := by
        have : (0 : ℚ) < ε.num.toNat := by exact_mod_cast ha
        have : (0 : ℚ) < ε.den := by exact_mod_cast ε.den_pos
        push_cast
        field_simp
    _ = (items.length : ℚ) ^ 2 / ε := by rw [hab]

/-! ### Correctness of the implementation -/

theorem roundAll_ret (items : List Item) (ws vs : Array Nat) (W c d : Nat)
    (hws : ∀ k, ws[k]?.getD 0 = itemWeight items k)
    (hvs : ∀ k, vs[k]?.getD 0 = itemValue items k) :
    ∀ k, (roundAll ws vs W c d k).ret.toList = (List.range k).map fun i =>
      if itemWeight items i ≤ W then itemValue items i * c / d else 0
  | 0 => rfl
  | k + 1 => by
      simp only [roundAll, TimeM.ret_bind, rd_ret, wr_ret, TimeM.ret_pure, hws, hvs,
        roundOne_ret, Array.toList_push, roundAll_ret items ws vs W c d hws hvs k,
        List.range_succ, List.map_append, List.map_cons, List.map_nil]

theorem roundAll_time_le (ws vs : Array Nat) (W c d : Nat) :
    ∀ k, (roundAll ws vs W c d k).time ≤ 7 * k
  | 0 => le_rfl
  | k + 1 => by
      have ih := roundAll_time_le ws vs W c d k
      have h1 := roundOne_time_le (ws[k]?.getD 0) W (vs[k]?.getD 0) c d
      simp only [roundAll, TimeM.time_bind, rd_time, wr_time, TimeM.time_tick,
        TimeM.time_pure, rd_ret]
      omega

/-- The profit array computed by `approx` stores the rounded profit of every item. -/
theorem roundAll_profit {ε : ℚ} (items : List Item) (W : Nat) (k : Nat) :
    (roundAll (loadItems #[] #[] items).ret.1 (loadItems #[] #[] items).ret.2 W
        (items.length * ε.den) (ε.num.toNat * fitMax W items) items.length).ret[k]?.getD 0 =
      roundedAt ε items W k := by
  rw [← Array.getElem?_toList, roundAll_ret items _ _ W _ _ (loadItems_weight items)
    (loadItems_value items)]
  rw [List.getElem?_map]
  unfold roundedAt scaledProfit
  rcases Nat.lt_or_ge k items.length with hk | hk
  · rw [List.getElem?_range hk]
    simp [itemWeight, itemValue]
  · rw [List.getElem?_eq_none (by simpa using hk)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hk]

theorem approx_ret_of_eq_zero (ε : ℚ) (items : List Item) (W : Nat)
    (h : fitMax W items = 0) : (approx ε items W).ret = { chosen := ∅, value := 0 } := by
  have hm := maxFit_ret items _ _ W (loadItems_weight items) (loadItems_value items)
    (loadItems #[] #[] items).ret.1.size
  rw [loadItems_size] at hm
  have hm' : (maxFit (loadItems #[] #[] items).ret.1 (loadItems #[] #[] items).ret.2 W
      (loadItems #[] #[] items).ret.1.size).ret = 0 := by rw [loadItems_size]; exact hm.trans h
  simp only [approx, loadChecked, TimeM.ret_bind, op_ret, hm', decide_true, ↓reduceIte,
    TimeM.ret_pure]

theorem approx_ret_of_ne_zero (ε : ℚ) (items : List Item) (W : Nat)
    (h : fitMax W items ≠ 0) :
    (approx ε items W).ret = (roundAndSolve ε items W (loadItems #[] #[] items).ret.1
      (loadItems #[] #[] items).ret.2 (fitMax W items) (loadItems_size items)).ret := by
  have hm := maxFit_ret items _ _ W (loadItems_weight items) (loadItems_value items)
    (loadItems #[] #[] items).ret.1.size
  rw [loadItems_size] at hm
  have hm' : (maxFit (loadItems #[] #[] items).ret.1 (loadItems #[] #[] items).ret.2 W
      (loadItems #[] #[] items).ret.1.size).ret = fitMax W items := by
    rw [loadItems_size]; exact hm
  simp only [approx, loadChecked, TimeM.ret_bind, op_ret, hm', decide_eq_false h,
    Bool.false_eq_true, ↓reduceIte]

theorem roundAndSolve_ret (ε : ℚ) (items : List Item) (W : Nat) (ws vs : Array Nat) (M : Nat)
    (hn : ws.size = items.length) :
    (roundAndSolve ε items W ws vs M hn).ret = (solveCore items ws
      (roundAll ws vs W (ws.size * ε.den) (ε.num.toNat * M) ws.size).ret vs W hn).ret := by
  unfold roundAndSolve
  rw [TimeM.ret_bind, TimeM.ret_bind, TimeM.ret_bind]
  rfl

/-- The profit array of `approx`, indexed by the loaded size. -/
private theorem roundAll_profit_size {ε : ℚ} (items : List Item) (W : Nat) :
    (fun i => (roundAll (loadItems #[] #[] items).ret.1 (loadItems #[] #[] items).ret.2 W
      ((loadItems #[] #[] items).ret.1.size * ε.den) (ε.num.toNat * fitMax W items)
      (loadItems #[] #[] items).ret.1.size).ret[i]?.getD 0) = roundedAt ε items W := by
  rw [loadItems_size]
  exact funext (roundAll_profit items W)

/-- The output of `approx` for $M > 0$: the run of `solveCore` on the rounded profits. -/
private theorem approx_solveCore {ε : ℚ} (items : List Item) (W : Nat)
    (h : fitMax W items ≠ 0) :
    let result := (approx ε items W).ret
    Feasible items W result.chosen ∧ result.value = totalValue items result.chosen ∧
      ∀ T : Finset (Fin items.length), Feasible items W T →
        totalProfit (roundedAt ε items W) items T ≤
          totalProfit (roundedAt ε items W) items result.chosen := by
  intro result
  obtain ⟨-, h1, h2, h3⟩ := solveCore_correct items (loadItems #[] #[] items).ret.1
    (roundAll (loadItems #[] #[] items).ret.1 (loadItems #[] #[] items).ret.2 W
        ((loadItems #[] #[] items).ret.1.size * ε.den) (ε.num.toNat * fitMax W items)
        (loadItems #[] #[] items).ret.1.size).ret
    (loadItems #[] #[] items).ret.2 W (loadItems_size items) (loadItems_weight items)
    (loadItems_value items)
  rw [roundAll_profit_size items W] at h3
  have hres := approx_ret_of_ne_zero ε items W h
  rw [roundAndSolve_ret] at hres
  simp only [result, hres]
  exact ⟨h1, h2, h3⟩

private theorem totalProfit_rounded_eq {ε : ℚ} {items : List Item} {W : Nat}
    {chosen : Finset (Fin items.length)} (h : Feasible items W chosen) :
    totalProfit (roundedAt ε items W) items chosen =
      ∑ i ∈ chosen,
        (items.get i).value * (items.length * ε.den) / (ε.num.toNat * fitMax W items) := by
  unfold totalProfit
  refine Finset.sum_congr rfl fun i hi => ?_
  have hget : items.getD i.val ⟨0, 0⟩ = items.get i := by
    simp [List.getD_eq_getElem?_getD]
  simp only [roundedAt, scaledProfit, hget, weight_le_of_feasible h hi, ↓reduceIte]

/-- **Additive loss of the rounded optimum.** For $0 < \varepsilon = a / b$ and
$M = $ `fitMax` $> 0$, the set $S$ returned by `approx` satisfies
$b\,v(T) \le b\,v(S) + a M$ for every feasible $T$, that is $v(T) \le v(S) + \varepsilon M$. -/
theorem approx_additive {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : Nat)
    (hM : fitMax W items ≠ 0) (T : Finset (Fin items.length)) (hT : Feasible items W T) :
    ε.den * totalValue items T ≤
      ε.den * totalValue items (approx ε items W).ret.chosen + ε.num.toNat * fitMax W items := by
  obtain ⟨hSf, -, hopt⟩ := approx_solveCore (ε := ε) items W hM
  have hn : 0 < items.length := by
    obtain ⟨j, -, -⟩ := fitMax_attained_index W items hM
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hK : 0 < ε.num.toNat * fitMax W items :=
    Nat.mul_pos (num_toNat_pos hε) (Nat.pos_of_ne_zero hM)
  have hSmax : ∀ U : Finset (Fin items.length), (∑ i ∈ U, (items.get i).weight) ≤ W →
      ∑ i ∈ U, (items.get i).value * (items.length * ε.den) / (ε.num.toNat * fitMax W items) ≤
        ∑ i ∈ (approx ε items W).ret.chosen,
          (items.get i).value * (items.length * ε.den) / (ε.num.toNat * fitMax W items) := by
    intro U hU
    have := hopt U hU
    rwa [totalProfit_rounded_eq hU, totalProfit_rounded_eq hSf] at this
  have h1 := optVal_le_add_of_scaledOpt (fun i => (items.get i).weight)
    (fun i => (items.get i).value * (items.length * ε.den)) W
    (ε.num.toNat * fitMax W items) hK hSmax
  have h2 := le_optVal (fun i => (items.get i).weight)
    (fun i => (items.get i).value * (items.length * ε.den)) W (T := T) hT
  have hsum : ∀ U : Finset (Fin items.length),
      ∑ i ∈ U, (items.get i).value * (items.length * ε.den) =
        totalValue items U * (items.length * ε.den) := by
    intro U
    rw [totalValue, Finset.sum_mul]
  have h3 := h2.trans h1
  simp only [hsum] at h3
  have key : items.length * (ε.den * totalValue items T) ≤
      items.length * (ε.den * totalValue items (approx ε items W).ret.chosen +
        ε.num.toNat * fitMax W items) := by
    nlinarith [h3]
  exact Nat.le_of_mul_le_mul_left key hn

/-- **Correctness of the knapsack FPTAS.** For every accuracy $0 < \varepsilon$, every list of
items and every capacity $W$, the set $S$ returned by `approx` is feasible, its reported value is
its true value $v(S)$, and every feasible set $T$ satisfies $(1 - \varepsilon) v(T) \le v(S)$. -/
theorem approx_correct {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : Nat) :
    let result := (approx ε items W).ret
    Feasible items W result.chosen ∧ result.value = totalValue items result.chosen ∧
      ∀ T : Finset (Fin items.length), Feasible items W T →
        (1 - ε) * (totalValue items T : ℚ) ≤ result.value := by
  by_cases hM : fitMax W items = 0
  · rw [approx_ret_of_eq_zero ε items W hM]
    refine ⟨by simp [Feasible, totalWeight], by simp [totalValue], fun T hT => ?_⟩
    have hzero : totalValue items T = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have := value_le_fitMax W items i (weight_le_of_feasible hT hi)
      omega
    simp [hzero]
  · obtain ⟨hSf, hSv, -⟩ := approx_solveCore (ε := ε) items W hM
    refine ⟨hSf, hSv, fun T hT => ?_⟩
    rw [hSv]
    set S := (approx ε items W).ret.chosen
    obtain ⟨j, hjw, hjv⟩ := fitMax_attained_index W items hM
    have hTj : Feasible items W {j} := by simpa [Feasible, totalWeight] using hjw
    have hA := approx_additive hε items W hM T hT
    have hB := approx_additive hε items W hM {j} hTj
    rw [show totalValue items {j} = fitMax W items from
      (Finset.sum_singleton _ _).trans hjv] at hB
    have hab := num_toNat_div_den hε
    have hb : (0 : ℚ) < ε.den := by exact_mod_cast ε.den_pos
    have hA' : (ε.den : ℚ) * totalValue items T ≤
        ε.den * totalValue items S + ε.num.toNat * fitMax W items := by exact_mod_cast hA
    have hB' : (ε.den : ℚ) * fitMax W items ≤
        ε.den * totalValue items S + ε.num.toNat * fitMax W items := by exact_mod_cast hB
    set a : ℚ := ((ε.num.toNat : ℕ) : ℚ)
    set b : ℚ := ((ε.den : ℕ) : ℚ)
    set vT : ℚ := ((totalValue items T : ℕ) : ℚ)
    set vS : ℚ := ((totalValue items S : ℕ) : ℚ)
    set m : ℚ := ((fitMax W items : ℕ) : ℚ)
    rw [← hab]
    have ha0 : 0 ≤ a := by positivity
    have hvT : 0 ≤ vT := by positivity
    have hvS : 0 ≤ vS := by positivity
    have hm : 0 ≤ m := by positivity
    rw [show (1 - a / b) * vT = ((b - a) * vT) / b by field_simp, div_le_iff₀ hb]
    rcases le_total vT m with hle | hle
    · rcases le_total a b with hab' | hab'
      · nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hab')]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hab') hvT]
    · nlinarith [mul_le_mul_of_nonneg_left hle ha0]

/-- **The FPTAS guarantee against the optimum.** For $0 < \varepsilon$,
$(1 - \varepsilon)\,\mathrm{OPT} \le v(S)$ for the set $S$ returned by `approx`. -/
theorem approx_optVal {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : Nat) :
    (1 - ε) * (optVal (fun i => (items.get i).weight) (fun i => (items.get i).value) W : ℚ) ≤
      (approx ε items W).ret.value := by
  obtain ⟨-, -, h⟩ := approx_correct hε items W
  obtain ⟨T, hT, hTv⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.powerset.filter
      (fun S => ∑ i ∈ S, (fun i => (items.get i).weight) i ≤ W))
    ⟨∅, by simp⟩ (fun S => ∑ i ∈ S, (fun i => (items.get i).value) i)
  have hTf : Feasible items W T := (Finset.mem_filter.mp hT).2
  have := h T hTf
  unfold optVal
  rw [hTv]
  exact this

/-! ### Instruction count -/

/-- **Instruction count of the FPTAS.** With $P' = \sum_i p'_i$, `approx` executes at most
$14 (n + 1)(P' + 1) + 41 n + 9$ word-RAM instructions: $5n$ for loading, $6n$ for $M$, one test,
and, if $M > 0$, two products, at most $7n$ for rounding and the bound of `solveCore_time_le`. -/
theorem approx_time_le_profit (ε : ℚ) (items : List Item) (W : Nat) :
    (approx ε items W).time ≤
      14 * (items.length + 1) * (profitTotal (roundedAt ε items W) items.length + 1) +
        41 * items.length + 9 := by
  have hsz := loadItems_size items
  have hm' : (maxFit (loadItems #[] #[] items).ret.1 (loadItems #[] #[] items).ret.2 W
      (loadItems #[] #[] items).ret.1.size).ret = fitMax W items := by
    rw [maxFit_ret items _ _ W (loadItems_weight items) (loadItems_value items), hsz]
    rfl
  have hP : profitTotal (fun i => (roundAll (loadItems #[] #[] items).ret.1
      (loadItems #[] #[] items).ret.2 W ((loadItems #[] #[] items).ret.1.size * ε.den)
      (ε.num.toNat * fitMax W items) (loadItems #[] #[] items).ret.1.size).ret[i]?.getD 0)
      (loadItems #[] #[] items).ret.1.size =
      profitTotal (roundedAt ε items W) items.length := by
    rw [roundAll_profit_size items W, hsz]
  have hsc := solveCore_time_le items (loadItems #[] #[] items).ret.1
    (roundAll (loadItems #[] #[] items).ret.1 (loadItems #[] #[] items).ret.2 W
        ((loadItems #[] #[] items).ret.1.size * ε.den) (ε.num.toNat * fitMax W items)
        (loadItems #[] #[] items).ret.1.size).ret
    (loadItems #[] #[] items).ret.2 W hsz
  rw [hP] at hsc
  have hsc' := hsc.trans (le_of_eq (show 14 * ((loadItems #[] #[] items).ret.1.size + 1) *
      (profitTotal (roundedAt ε items W) items.length + 1) +
      23 * (loadItems #[] #[] items).ret.1.size + 6 =
      14 * (items.length + 1) * (profitTotal (roundedAt ε items W) items.length + 1) +
      23 * items.length + 6 by rw [hsz]))
  have hr := roundAll_time_le (loadItems #[] #[] items).ret.1 (loadItems #[] #[] items).ret.2 W
    ((loadItems #[] #[] items).ret.1.size * ε.den) (ε.num.toNat * fitMax W items)
    (loadItems #[] #[] items).ret.1.size
  have h0 : 0 ≤ 14 * (items.length + 1) * (profitTotal (roundedAt ε items W) items.length + 1) :=
    Nat.zero_le _
  simp only [approx, roundAndSolve, loadChecked, TimeM.time_bind, loadItems_time, maxFit_time,
    op_time, op_ret, hm']
  by_cases hz : fitMax W items = 0
  · simp only [hz, decide_true, ↓reduceIte, TimeM.time_pure]
    omega
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.time_bind, op_time,
      op_ret]
    omega

/-- **Polynomial instruction count of the FPTAS.** For $0 < \varepsilon$, `approx` executes at
most $14 (n + 1)(n^2 / \varepsilon + 1) + 41 n + 9$ word-RAM instructions. -/
theorem approx_time_le {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : Nat) :
    ((approx ε items W).time : ℚ) ≤
      14 * (items.length + 1) * ((items.length : ℚ) ^ 2 / ε + 1) + 41 * items.length + 9 := by
  have h := approx_time_le_profit ε items W
  have hP : (profitTotal (roundedAt ε items W) items.length : ℚ) ≤ (items.length : ℚ) ^ 2 / ε := by
    by_cases hM : fitMax W items = 0
    · have : profitTotal (roundedAt ε items W) items.length = 0 := by
        unfold profitTotal
        apply Finset.sum_eq_zero
        intro k _
        simp [roundedAt, scaledProfit, hM]
      rw [this]
      push_cast
      positivity
    · exact (sum_scaledProfit_le hε items W (Nat.pos_of_ne_zero hM)).2
  have h' : ((approx ε items W).time : ℚ) ≤
      14 * (items.length + 1) * ((profitTotal (roundedAt ε items W) items.length : ℚ) + 1) +
        41 * items.length + 9 := by exact_mod_cast h
  have hn : (0 : ℚ) ≤ 14 * (items.length + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right hP 1) hn]

/-- **Cubic instruction count of the FPTAS.** For $0 < \varepsilon \le 1$, `approx` executes at
most $106 n^3 / \varepsilon + 1$ word-RAM instructions, that is $O(n^3 / \varepsilon)$. -/
theorem approx_time_le_cubic {ε : ℚ} (hε : 0 < ε) (hε1 : ε ≤ 1) (items : List Item)
    (W : Nat) : ((approx ε items W).time : ℚ) ≤ 106 * (items.length : ℚ) ^ 3 / ε + 1 := by
  rcases Nat.eq_zero_or_pos items.length with h0 | hpos
  · have hnil : items = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    have : (approx ε ([] : List Item) W).time = 1 := by
      simp [approx, loadChecked, loadItems, maxFit]
    rw [this]
    simp
  · have h := approx_time_le hε items W
    set n : ℚ := ((items.length : ℕ) : ℚ)
    have hn : 1 ≤ n := Nat.one_le_cast.mpr hpos
    set t : ℚ := 1 / ε
    have ht : 1 ≤ t := by rw [le_div_iff₀ hε]; linarith
    have hdiv : ∀ x : ℚ, x / ε = x * t := fun x => by simp [t, div_eq_mul_inv]
    rw [hdiv] at h ⊢
    have h1 : n ≤ n ^ 3 * t := by nlinarith [pow_le_pow_right₀ hn (show 1 ≤ 3 by norm_num)]
    have h2 : n ^ 2 * t ≤ n ^ 3 * t := by
      have : n ^ 2 ≤ n ^ 3 := pow_le_pow_right₀ hn (by norm_num)
      nlinarith
    have h3 : 1 ≤ n ^ 3 * t := by nlinarith [one_le_pow₀ (n := 3) hn]
    nlinarith

/-! ### Input encoding and operand widths -/

open MetaMathlibExt MetaMathlibExt.BitstringEncoding

/-- **Binary encoding of an FPTAS input.** A binary encoding with individually framed items,
decoded given the end of the input, with the codecs of
`MathlibExt.Computability.BinaryNatEncoding`: the absolute value of the numerator and the
denominator of the accuracy (for $\varepsilon > 0$ the numerator itself), then the capacity, then
the list of (weight, value) pairs. The list has neither a count nor a terminator, so the encoding
is not self-delimiting: for the same accuracy and capacity, the encoding with no items is a strict
prefix of the encoding with one item. -/
def encodeInput (ε : ℚ) (items : List Item) (W : Nat) : List Bool :=
  bitEncode ((ε.num.natAbs, ε.den), (W, items.map fun i => (i.weight, i.value)))

/-- **Decoding a complete encoding.** Reading back the whole of `encodeInput` recovers the absolute
value of the accuracy's numerator (the numerator itself for $\varepsilon > 0$), its denominator,
the capacity and the ordered item data. -/
theorem decode_encodeInput (ε : ℚ) (items : List Item) (W : Nat) :
    bitDecode (encodeInput ε items W) =
      some ((ε.num.natAbs, ε.den), (W, items.map fun i => (i.weight, i.value))) :=
  bitDecode_bitEncode _

/-- Binary length of the item list in `encodeInput`. -/
def itemsLength : List Item → Nat
  | [] => 0
  | x :: xs => 4 * Nat.size x.weight + 2 * Nat.size x.value + 3 + itemsLength xs

private theorem length_bitEncode_items : ∀ items : List Item,
    (bitEncode (items.map fun i => (i.weight, i.value))).length = itemsLength items
  | [] => rfl
  | x :: xs => by
      change (((x.weight, x.value) :: xs.map fun i => (i.weight, i.value)).map bitEncode
        |>.map delimit).flatten.length = _
      simp only [List.map_cons, List.flatten_cons, List.length_append, length_delimit,
        BinaryNatEncoding.bitEncode_pair_nat_length, itemsLength]
      rw [← length_bitEncode_items xs]
      change _ = _ + (((xs.map fun i => (i.weight, i.value)).map bitEncode).map
        delimit).flatten.length
      omega

/-- **Length of the input encoding.** With $\ell(x)$ the number of binary digits of $x$ and $a$ the
absolute value of the numerator of $\varepsilon$, the encoding has length
$4 \ell(a) + 2 \ell(b) + 4 + 2 \ell(W) + \sum_i (4 \ell(w_i) + 2 \ell(v_i) + 3)$. -/
theorem length_encodeInput (ε : ℚ) (items : List Item) (W : Nat) :
    (encodeInput ε items W).length =
      4 * Nat.size ε.num.natAbs + 2 * Nat.size ε.den + 4 + 2 * Nat.size W +
        itemsLength items := by
  change (delimit (bitEncode (ε.num.natAbs, ε.den)) ++
    (delimit (bitEncode W) ++ bitEncode (items.map fun i => (i.weight, i.value)))).length = _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
    BinaryNatEncoding.length_bitEncode, length_bitEncode_items]
  omega

private theorem length_le_itemsLength : ∀ items : List Item, 3 * items.length ≤ itemsLength items
  | [] => le_rfl
  | x :: xs => by
      have := length_le_itemsLength xs
      simp only [itemsLength, List.length_cons]
      omega

private theorem size_le_itemsLength : ∀ (items : List Item) (k : Nat), k < items.length →
    4 * Nat.size (itemWeight items k) + 2 * Nat.size (itemValue items k) + 3 * items.length ≤
      itemsLength items
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | x :: xs, 0, _ => by
      have := length_le_itemsLength xs
      simp only [itemsLength, itemWeight, itemValue, List.getD_cons_zero, List.length_cons]
      omega
  | x :: xs, k + 1, h => by
      have := size_le_itemsLength xs k (by simpa using h)
      simp only [itemsLength, itemWeight, itemValue, List.getD_cons_succ, List.length_cons] at *
      omega

private theorem two_pow_add_two_pow_le (a b c : Nat) (ha : a ≤ c) (hb : b ≤ c) :
    2 ^ a + 2 ^ b ≤ 2 ^ (c + 1) := by
  have h1 := Nat.pow_le_pow_right (by norm_num : 0 < 2) ha
  have h2 := Nat.pow_le_pow_right (by norm_num : 0 < 2) hb
  rw [Nat.pow_succ]
  omega

private theorem sum_weight_lt : ∀ items : List Item,
    (items.map Item.weight).sum < 2 ^ itemsLength items
  | [] => by simp [itemsLength]
  | x :: xs => by
      have ih := sum_weight_lt xs
      have hx := Nat.lt_size_self x.weight
      simp only [List.map_cons, List.sum_cons, itemsLength]
      have := two_pow_add_two_pow_le (Nat.size x.weight) (itemsLength xs)
        (4 * Nat.size x.weight + 2 * Nat.size x.value + 2 + itemsLength xs) (by omega) (by omega)
      rw [show 4 * Nat.size x.weight + 2 * Nat.size x.value + 3 + itemsLength xs =
        4 * Nat.size x.weight + 2 * Nat.size x.value + 2 + itemsLength xs + 1 by omega]
      omega

private theorem sum_value_lt : ∀ items : List Item,
    (items.map Item.value).sum < 2 ^ itemsLength items
  | [] => by simp [itemsLength]
  | x :: xs => by
      have ih := sum_value_lt xs
      have hx := Nat.lt_size_self x.value
      simp only [List.map_cons, List.sum_cons, itemsLength]
      have := two_pow_add_two_pow_le (Nat.size x.value) (itemsLength xs)
        (4 * Nat.size x.weight + 2 * Nat.size x.value + 2 + itemsLength xs) (by omega) (by omega)
      rw [show 4 * Nat.size x.weight + 2 * Nat.size x.value + 3 + itemsLength xs =
        4 * Nat.size x.weight + 2 * Nat.size x.value + 2 + itemsLength xs + 1 by omega]
      omega

private theorem totalWeight_univ (items : List Item) :
    totalWeight items Finset.univ = (items.map Item.weight).sum := by
  simp [totalWeight, List.get_eq_getElem]

private theorem totalValue_univ (items : List Item) :
    totalValue items Finset.univ = (items.map Item.value).sum := by
  simp [totalValue, List.get_eq_getElem]

private theorem mul_lt_two_pow {x y a b : Nat} (hx : x < 2 ^ a) (hy : y < 2 ^ b) :
    x * y < 2 ^ (a + b) := by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul'' hx hy

private theorem lt_two_pow_of_le {x a L : Nat} (hx : x < 2 ^ a) (h : a ≤ L) : x < 2 ^ L :=
  lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) h)

private theorem profitTotal_le_sq {ε : ℚ} (items : List Item) (W : Nat) :
    profitTotal (roundedAt ε items W) items.length ≤ items.length * (items.length * ε.den) := by
  by_cases hM : fitMax W items = 0
  · have : profitTotal (roundedAt ε items W) items.length = 0 := by
      unfold profitTotal
      apply Finset.sum_eq_zero
      intro k _
      simp [roundedAt, scaledProfit, hM]
    omega
  · unfold profitTotal
    calc ∑ k ∈ Finset.range items.length, roundedAt ε items W k
        ≤ ∑ _k ∈ Finset.range items.length, items.length * ε.den :=
          Finset.sum_le_sum fun k _ =>
            (roundedAt_le items W (Nat.pos_of_ne_zero hM) k).trans (Nat.div_le_self _ _)
      _ = items.length * (items.length * ε.den) := by simp

/-- **Operand widths of the FPTAS.** Let $0 < \varepsilon$ and let $L$ be the length of
`encodeInput`. Then the following are below $2^L$: (1) every item weight and value (the contents
of the arrays read in every run, also when $M = 0$); (2) the capacity; (3) the numerator $a$ and
the denominator $b$; (4) the largest fitting value $M$; (5) the products $c = n b$ and $d = a M$;
(6) every rounding product $v_i c$ (each quotient $\lfloor v_i c / d \rfloor$ is at most its
product); (7) `ProfitDP.wordBound` of the rounded profits, which is at least $n + 1$ and so
bounds every loop counter of `loadItems`, `maxFit` and `roundAll`. `approx_run_width_lt`
derives the bounds for the run of `ProfitDP.solveCore` from (7). -/
theorem approx_operands_lt {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : Nat) :
    let L := (encodeInput ε items W).length
    (∀ k < items.length, itemWeight items k < 2 ^ L ∧ itemValue items k < 2 ^ L) ∧
      W < 2 ^ L ∧ ε.num.toNat < 2 ^ L ∧ ε.den < 2 ^ L ∧ fitMax W items < 2 ^ L ∧
      items.length * ε.den < 2 ^ L ∧ ε.num.toNat * fitMax W items < 2 ^ L ∧
      (∀ k < items.length, itemValue items k * (items.length * ε.den) < 2 ^ L) ∧
      wordBound (roundedAt ε items W) items W < 2 ^ L := by
  intro L
  have hL := length_encodeInput ε items W
  have hn3 := length_le_itemsLength items
  have hden := Nat.lt_size_self ε.den
  have hW := Nat.lt_size_self W
  have hn := Nat.lt_two_pow_self (n := items.length)
  have hnum : ε.num.toNat = ε.num.natAbs := by
    have := Rat.num_pos.mpr hε
    omega
  have ha := Nat.lt_size_self ε.num.natAbs
  have hitem : ∀ k < items.length, itemWeight items k < 2 ^ L ∧ itemValue items k < 2 ^ L ∧
      Nat.size (itemValue items k) + 3 * items.length ≤ itemsLength items := by
    intro k hk
    have hs := size_le_itemsLength items k hk
    exact ⟨lt_two_pow_of_le (Nat.lt_size_self _) (by omega),
      lt_two_pow_of_le (Nat.lt_size_self _) (by omega), by omega⟩
  have hM : fitMax W items < 2 ^ L ∧
      Nat.size (fitMax W items) + 3 * items.length ≤ itemsLength items := by
    by_cases h0 : fitMax W items = 0
    · rw [h0]
      exact ⟨Nat.two_pow_pos _, by simp; omega⟩
    · obtain ⟨j, -, hjv⟩ := fitMax_attained_index W items h0
      have := hitem j.val j.isLt
      rw [itemValue_eq items j.isLt, hjv] at this
      exact ⟨this.2.1, this.2.2⟩
  refine ⟨fun k hk => ⟨(hitem k hk).1, (hitem k hk).2.1⟩,
    lt_two_pow_of_le hW (by omega), by rw [hnum]; exact lt_two_pow_of_le ha (by omega),
    lt_two_pow_of_le hden (by omega), hM.1,
    lt_two_pow_of_le (mul_lt_two_pow hn hden) (by omega),
    by rw [hnum]; exact lt_two_pow_of_le (mul_lt_two_pow ha (Nat.lt_size_self _)) (by omega),
    fun k hk => lt_two_pow_of_le (mul_lt_two_pow (Nat.lt_size_self _)
      (mul_lt_two_pow hn hden)) (by have := (hitem k hk).2.2; omega), ?_⟩
  -- The word bound: four terms, each at most `2 ^ (L - 3)`.
  have hP := profitTotal_le_sq (ε := ε) items W
  have hcells : (items.length + 1) * (profitTotal (roundedAt ε items W) items.length + 1) ≤
      2 ^ (3 * items.length + Nat.size ε.den) := by
    have h1 : items.length + 1 ≤ 2 ^ items.length := hn
    have h2 : items.length * items.length < 2 ^ (2 * items.length) := by
      rw [show 2 * items.length = items.length + items.length by omega, Nat.pow_add]
      exact Nat.mul_lt_mul'' hn hn
    have h3 : items.length * (items.length * ε.den) + 1 ≤
        2 ^ (2 * items.length + Nat.size ε.den) := by
      rw [Nat.pow_add, ← Nat.mul_assoc]
      have := Nat.mul_lt_mul'' h2 hden
      nlinarith [Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h2)) (le_refl ε.den)]
    calc (items.length + 1) * (profitTotal (roundedAt ε items W) items.length + 1)
        ≤ 2 ^ items.length * 2 ^ (2 * items.length + Nat.size ε.den) :=
          Nat.mul_le_mul h1 (by omega)
      _ = 2 ^ (3 * items.length + Nat.size ε.den) := by rw [← Nat.pow_add]; ring_nf
  have htw : totalWeight items Finset.univ < 2 ^ itemsLength items := by
    rw [totalWeight_univ]; exact sum_weight_lt items
  have htv : totalValue items Finset.univ < 2 ^ itemsLength items := by
    rw [totalValue_univ]; exact sum_value_lt items
  have he : ∀ a, a + 3 ≤ L → 2 ^ a ≤ 2 ^ (L - 3) := fun a h =>
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL3 : 4 * 2 ^ (L - 3) ≤ 2 ^ L := by
    rw [show 4 = 2 ^ 2 from rfl, ← Nat.pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 := he (3 * items.length + Nat.size ε.den) (by omega)
  have e2 := he (itemsLength items) (by omega)
  have e3 := he (Nat.size W) (by omega)
  have hpos : 0 < 2 ^ (L - 3) := Nat.two_pow_pos _
  simp only [wordBound]
  omega

theorem fitMaxN_mono (W : Nat) (items : List Item) {k m : Nat} (h : k ≤ m) :
    fitMaxN W items k ≤ fitMaxN W items m := by
  induction m with
  | zero => rw [Nat.le_zero.mp h]
  | succ m ih =>
      rcases Nat.lt_or_ge k (m + 1) with hlt | hge
      · refine (ih (by omega)).trans ?_
        simp only [fitMaxN]
        split <;> omega
      · rw [show k = m + 1 by omega]

/-- **The run of `approx` on $L$-bit words.** Let $L$ be the length of `encodeInput`, and
$0 < \varepsilon$. Every intermediate maximum of `maxFit` is below $2^L$, and the run of
`ProfitDP.solveCore` on the loaded weight and value arrays and the rounded profit array that
`approx` writes is `RunWithin` $2^L - 1$: every index into an array, the profit sums, the item
data and profits read, every cell of the computed table and every candidate formed from it,
every intermediate result of the scan, the state of the reconstruction at every row, and the
reported value are below $2^L$. When $M > 0$, `approx` runs `solveCore` on exactly these arrays
(`approx_ret_of_ne_zero`). -/
theorem approx_run_width_lt {ε : ℚ} (hε : 0 < ε) (items : List Item) (W : Nat) :
    let L := (encodeInput ε items W).length
    let ws := (loadItems #[] #[] items).ret.1
    let vs := (loadItems #[] #[] items).ret.2
    let ps := (roundAll ws vs W (ws.size * ε.den) (ε.num.toNat * fitMax W items) ws.size).ret
    (∀ k ≤ items.length, fitMaxN W items k < 2 ^ L) ∧ RunWithin ws ps vs W (2 ^ L - 1) := by
  intro L ws vs ps
  obtain ⟨-, -, -, -, hM, -, -, -, hB⟩ := approx_operands_lt hε items W
  refine ⟨fun k hk => lt_of_le_of_lt (fitMaxN_mono W items hk) hM, ?_⟩
  have hrun := solveCore_run_bounds items ws ps vs W (loadItems_size items)
    (loadItems_weight items) (loadItems_value items)
  have hpr : (fun i => ps[i]?.getD 0) = roundedAt ε items W := roundAll_profit_size items W
  rw [hpr] at hrun
  exact hrun.mono (Nat.le_sub_one_of_lt hB)

/-- **Instruction count in terms of the input length.** For $0 < \varepsilon \le 1$, with $L$
the length of `encodeInput`, `approx` executes at most $106 L^3 / \varepsilon + 1$ word-RAM
instructions on words of $L$ bits (`approx_operands_lt`). -/
theorem approx_time_le_length {ε : ℚ} (hε : 0 < ε) (hε1 : ε ≤ 1) (items : List Item)
    (W : Nat) :
    ((approx ε items W).time : ℚ) ≤ 106 * ((encodeInput ε items W).length : ℚ) ^ 3 / ε + 1 := by
  have h := approx_time_le_cubic hε hε1 items W
  have hn : (items.length : ℚ) ≤ (encodeInput ε items W).length := by
    have := length_le_itemsLength items
    have := length_encodeInput ε items W
    exact_mod_cast (show items.length ≤ (encodeInput ε items W).length by omega)
  have hcube : (items.length : ℚ) ^ 3 ≤ ((encodeInput ε items W).length : ℚ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hn 3
  have : 106 * (items.length : ℚ) ^ 3 / ε ≤ 106 * ((encodeInput ε items W).length : ℚ) ^ 3 / ε :=
    div_le_div_of_nonneg_right (by linarith) hε.le
  linarith

end Cslib.Algorithms.Lean.TimeM.Knapsack.FPTAS
