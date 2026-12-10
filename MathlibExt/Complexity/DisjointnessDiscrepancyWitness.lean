/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.Disjointness
public import MathlibExt.Computability.CommunicationComplexity.Discrepancy
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Convexity Discrepancy

/-- **A discrepancy witness for set disjointness.** Under any joint law on two subsets of an
$n$-element universe, $n>0$, let $q$ be the chance they intersect. Some coordinate $i$ gives
a rectangle (both sets contain $i$) with absolute disjointness discrepancy at least $q/n$.
The disjointness function is true when the sets do not intersect.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 5, opening of Lower bounds for Disjointness in the
Number-on-Forehead model, p. 68. -/
theorem exists_coordinate_discrepancy {n : ℕ} (hn : 0 < n)
    (μ : StdSimplex ℝ ((Fin n → Bool) × (Fin n → Bool))) :
    let q := ∑ z, if disjFn n z.1 z.2 then μ.weights z else 0
    ∃ i : Fin n, q / n ≤ |∑ z, if z.1 i = true ∧ z.2 i = true then
      μ.weights z * bitSign (!(disjFn n z.1 z.2)) else 0| := by
  classical
  intro q
  let w (i : Fin n) (z : (Fin n → Bool) × (Fin n → Bool)) :=
    if z.1 i = true ∧ z.2 i = true then μ.weights z else 0
  have nn (i z) : 0 ≤ w i z := by unfold w; split <;> simp [μ.weights_nonneg]
  have union : q ≤ ∑ i, ∑ z, w i z := by
    rw [sum_comm]
    apply sum_le_sum
    intro z _
    split_ifs with hit
    · obtain ⟨i, hi⟩ := of_decide_eq_true hit
      simpa [w, hi] using single_le_sum (fun j _ => nn j z) (mem_univ i)
    · exact sum_nonneg fun i _ => nn i z
  obtain ⟨i, hi⟩ : ∃ i, q / n ≤ ∑ z, w i z := by
    by_contra! no
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have lt := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin n)) (fun i _ => no i)
    have pos : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lt
    rw [mul_comm (n : ℝ), div_mul_cancel₀ _ pos] at lt
    exact union.not_gt lt
  refine ⟨i, ?_⟩
  have same (z : (Fin n → Bool) × (Fin n → Bool)) :
      (if z.1 i = true ∧ z.2 i = true then μ.weights z * bitSign (!(disjFn n z.1 z.2)) else 0) =
      w i z := by
    by_cases hit : z.1 i = true ∧ z.2 i = true
    · have d : disjFn n z.1 z.2 = true := decide_eq_true ⟨i, hit⟩
      simp [w, hit, d, bitSign]
    · simp [w, hit]
  simp_rw [same]; exact hi.trans (le_abs_self _)

end MathlibExt.Computability.CommunicationComplexity
