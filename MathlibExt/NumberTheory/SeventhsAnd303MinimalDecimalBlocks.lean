/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Least decimal periods of proper sevenths and two fractions of denominator 303 -/

namespace MetaMathlibExt
open scoped Fin.NatCast

private def repeatBlock {k : ℕ} [NeZero k] (b : Fin k → Fin 10) (n : ℕ) : Fin 10 := b (n : Fin k)

private lemma block_value {k : ℕ} [NeZero k] (b : Fin k → Fin 10) :
    Real.ofDigits (repeatBlock b) =
      (∑ i ∈ Finset.range k, Real.ofDigitsTerm (repeatBlock b) i) +
        ((10:ℝ)^k)⁻¹ * Real.ofDigits (repeatBlock b) := by
  have H (i : ℕ) : repeatBlock b (i+k)=repeatBlock b i := by
    apply congrArg b; apply Fin.ext; simp only [Fin.val_natCast,Nat.add_mod_right]
  simpa only [H,Nat.cast_ofNat] using Real.ofDigits_eq_sum_add_ofDigits (repeatBlock b) k

private def seven : Fin 6 → Fin 6 → Fin 10 := ![
  ![1,4,2,8,5,7], ![2,8,5,7,1,4], ![4,2,8,5,7,1],
  ![5,7,1,4,2,8], ![7,1,4,2,8,5], ![8,5,7,1,4,2]]
private def other : Fin 2 → Fin 4 → Fin 10 := ![![0,0,3,3], ![0,9,2,4]]

private lemma sums7 (j : Fin 6) : Real.ofDigits (repeatBlock (seven j))=(j.val+1)/7 := by
  have H := block_value (seven j)
  have partialSum : (∑ i ∈ Finset.range 6, Real.ofDigitsTerm (repeatBlock (seven j)) i) =
      ((j.val+1:ℝ)*142857)/1000000 := by
    fin_cases j <;> norm_num [Finset.sum_range_succ,Real.ofDigitsTerm,repeatBlock,seven,Fin.isValue]
  rw [partialSum] at H; norm_num at H; linarith

private lemma sums303 (j : Fin 2) :
    Real.ofDigits (repeatBlock (other j))=(![1,28]:Fin 2 → ℝ) j/303 := by
  have H := block_value (other j)
  have partialSum : (∑ i ∈ Finset.range 4, Real.ofDigitsTerm (repeatBlock (other j)) i) =
      ((![1,28]:Fin 2 → ℝ) j)*33/10000 := by
    fin_cases j <;> norm_num [Finset.sum_range_succ,Real.ofDigitsTerm,repeatBlock,other,Fin.isValue]
  rw [partialSum] at H; norm_num at H; linarith

private lemma least {k : ℕ} [NeZero k] (b : Fin k → Fin 10)
    (h : ∀ r : Fin k, r≠0 → ∃ i : Fin k, b (i+r)≠b i) (d : ℕ) :
    Function.Periodic (repeatBlock b) d ↔ k ∣ d := by
  have small : ∀ i : Fin k, ((i.val:ℕ):Fin k)=i := fun i ↦ Fin.ext (Nat.mod_eq_of_lt i.isLt)
  constructor
  · intro H
    by_contra D
    have nz : (d:Fin k)≠0 := Fin.natCast_eq_zero.not.mpr D
    obtain ⟨i,I⟩ := h _ nz
    exact I (by simpa [repeatBlock,small] using H i.val)
  · intro D i; change b ((i+d:ℕ):Fin k)=b (i:Fin k)
    apply congrArg b; apply Fin.ext; simp only [Fin.val_natCast]
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd D,add_zero,Nat.mod_mod]

/-- **Least decimal periods for sevenths and denominator 303.**
For $j = 1, \ldots, 6$, the digit sequence after the decimal point of $j/7$ repeats the block
$142857$, $285714$, $428571$, $571428$, $714285$, $857142$ respectively: the real number whose
digits after the point repeat that block equals $j/7$. Likewise the blocks $0033$ and $0924$, with
their leading zeros, give $1/303$ and $28/303$. A natural number $d$ satisfies "digit $n + d$
equals digit $n$ for every $n$" if and only if $6 \mid d$ for each of the six sevenths, and if and
only if $4 \mid d$ for each of the two fractions with denominator $303$. So $d = 0$ is admitted,
and the least positive periods are $6$ and $4$. Finally $1543/303 = 5 + 0.\overline{0924}$.

Source: K. Conrad, [*Euler’s theorem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/eulerthm.pdf),
§4, Example 4.4 and Remark 4.5, p. 6, for these examples and their least periods. The criterion
for every shift $d$ is derived here. -/
public theorem sevenths_and_303_minimal_decimal_blocks :
    let S : Fin 6 → Fin 6 → Fin 10 := ![![1,4,2,8,5,7], ![2,8,5,7,1,4], ![4,2,8,5,7,1],
      ![5,7,1,4,2,8], ![7,1,4,2,8,5], ![8,5,7,1,4,2]]
    let T : Fin 2 → Fin 4 → Fin 10 := ![![0,0,3,3], ![0,9,2,4]]
    (∀ j : Fin 6, Real.ofDigits (fun n : ℕ ↦ S j n) = (j.val + 1) / 7 ∧
      ∀ d : ℕ, Function.Periodic (fun n : ℕ ↦ S j n) d ↔ 6 ∣ d) ∧
    (∀ j : Fin 2, Real.ofDigits (fun n : ℕ ↦ T j n) = (![1,28] : Fin 2 → ℝ) j / 303 ∧
      ∀ d : ℕ, Function.Periodic (fun n : ℕ ↦ T j n) d ↔ 4 ∣ d) ∧
    (1543 / 303 : ℝ) = 5 + Real.ofDigits (fun n : ℕ ↦ T 1 n) := by
  refine ⟨fun i ↦ ⟨sums7 i,least (seven i) ?_⟩,fun i ↦ ⟨sums303 i,least (other i) ?_⟩,?_⟩
  · exact (show ∀ j (r : Fin 6), r≠0 → ∃ t, seven j (t+r)≠seven j t by decide +kernel) i
  · exact (show ∀ j (r : Fin 4), r≠0 → ∃ t, other j (t+r)≠other j t by decide +kernel) i
  · have H := sums303 1; change _=5+Real.ofDigits (repeatBlock (other 1)); rw [H]; norm_num

end MetaMathlibExt
