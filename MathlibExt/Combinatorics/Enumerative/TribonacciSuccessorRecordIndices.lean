/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Enumerative.TrithoffRowDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.TrithoffRowNumber

/-!
# Digit signs in Tribonacci successor records

Clearing a selected digit gives a smaller number. Its successor is obtained by
shifting the modified word, even if the chosen representation of that number
is different. The strict comparison to this smaller number detects the sign
of the deleted digit's contribution without using any property of the slope.
-/

namespace MetaMathlibExt

private theorem value_set_zero_add {w : List ℕ} {i : ℕ} (hi : w.getD i 0 = 1) :
    tribonacciValue (w.set i 0) + tribonacci (i + 3) = tribonacciValue w := by
  have hil : i < w.length := by
    by_contra! h
    rw [List.getD_eq_default _ _ h] at hi
    omega
  have him : i ∈ Finset.range w.length := Finset.mem_range.mpr hil
  unfold tribonacciValue
  simp only [List.length_set]
  rw [← Finset.sum_erase_add _ (fun j => (w.set i 0).getD j 0 * tribonacci (j + 3)) him,
    ← Finset.sum_erase_add _ (fun j => w.getD j 0 * tribonacci (j + 3)) him]
  have hz : (w.set i 0).getD i 0 = 0 := by
    rw [List.getD_eq_getElem _ _ (by simpa using hil), List.getElem_set_self]
  simp only [hz, hi, zero_mul, add_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Finset.ne_of_mem_erase hj).symm,
    ← List.getD_eq_getElem?_getD]

private theorem tribonacci_add_three_pos (i : ℕ) : 0 < tribonacci (i + 3) := by
  induction i with
  | zero => decide
  | succ i ih =>
    rw [tribonacci.eq_4]
    change 0 < tribonacci (i + 1 + 2) at ih
    omega

-- The cubic hypothesis belongs to the original statement, but deletion works at any slope.
set_option linter.unusedVariables false in
/-- **Indices used by records of the Tribonacci successor.** Let $T_n$ be the Tribonacci numbers
($T_0 = T_1 = 0$, $T_2 = 1$, $T_{n+3} = T_{n+2} + T_{n+1} + T_n$) and let $\alpha$ be a real
number with $\alpha^3 = \alpha^2 + \alpha + 1$. For each $n$ fix a Tribonacci representation
$R(n) = (r_0, r_1, \dots, r_{\ell-1})$ of $n$: digits in $\{0, 1\}$ with no three consecutive
ones and $n = \sum_i r_i T_{i+3}$. Let $\mathrm{out}(n) = \sum_i r_i T_{i+4}$ be the Tribonacci
successor of $n$. Call $n$ a positive record if $n > 0$ and
$\mathrm{out}(m) - \alpha m < \mathrm{out}(n) - \alpha n$ for every $m < n$, and a negative
record if $n > 0$ and $\mathrm{out}(n) - \alpha n < \mathrm{out}(m) - \alpha m$ for every
$m < n$. If the digit $r_i$ of $R(n)$ equals $1$, then $T_{i+4} - \alpha T_{i+3} > 0$ when $n$
is a positive record, and $T_{i+4} - \alpha T_{i+3} < 0$ when $n$ is a negative record.

Source: E. Chen et al., *Generalizing the Wythoff Array and Other Fibonacci Facts to
Tribonacci Numbers*, Journal of Integer Sequences 28 (2025), Article 25.5.4,
Proposition 4, part 1 and its negative analogue (`jis-2025-25.5.4-prop-4`). -/
public theorem tribonacciSucc_record_indices (α : ℝ) (hα : α ^ 3 = α ^ 2 + α + 1)
    (R : ℕ → List ℕ) (hR : ∀ n, IsTribonacciRepr (R n) n) (n : ℕ) (i : ℕ)
    (hi : (R n).getD i 0 = 1) :
    ((0 < n ∧ ∀ m < n, (tribonacciValue (0 :: R m) : ℝ) - α * m <
        tribonacciValue (0 :: R n) - α * n) →
      0 < (tribonacci (i + 4) : ℝ) - α * tribonacci (i + 3)) ∧
    ((0 < n ∧ ∀ m < n, (tribonacciValue (0 :: R n) : ℝ) - α * n <
        tribonacciValue (0 :: R m) - α * m) →
      (tribonacci (i + 4) : ℝ) - α * tribonacci (i + 3) < 0) := by
  let w := (R n).set i 0
  let m := tribonacciValue w
  have hb : ∀ d ∈ w, d ≤ 1 := by
    intro d hd
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact (hR n).1 d hd
    · exact Nat.zero_le _
  have hv : m + tribonacci (i + 3) = n := (value_set_zero_add hi).trans (hR n).2.2
  have hm : m < n := by
    have hp := tribonacci_add_three_pos i
    omega
  have hs := value_set_zero_add (w := 0 :: R n) (i := i + 1) (by simpa using hi)
  simp only [List.set_cons_succ] at hs
  change tribonacciValue (0 :: w) + tribonacci (i + 4) = tribonacciValue (0 :: R n) at hs
  rw [tribonacciValue_cons_zero_of_noncanonical w (R m) m hb rfl (hR m)] at hs
  have hv' := congrArg (fun k : ℕ => (k : ℝ)) hv
  have hs' := congrArg (fun k : ℕ => (k : ℝ)) hs
  simp only [Nat.cast_add] at hv' hs'
  have hsplit : (tribonacciValue (0 :: R n) : ℝ) - α * n =
      ((tribonacciValue (0 :: R m) : ℝ) - α * m) +
        ((tribonacci (i + 4) : ℝ) - α * tribonacci (i + 3)) := by
    rw [← hv', ← hs']
    ring
  exact ⟨fun h => by linarith only [hsplit, h.2 m hm],
    fun h => by linarith only [hsplit, h.2 m hm]⟩

end MetaMathlibExt
