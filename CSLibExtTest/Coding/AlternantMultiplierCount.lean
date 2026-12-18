/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.AlternantMultiplierCount
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

open Cslib.CodingTheory.Alternant Polynomial Finset

namespace CSLibExtTest.Coding.AlternantMultiplierCount

private abbrev K := GaloisField 2 2

/-- **Sharp count with a zero coordinate over the four-element field.** There are three
distinct evaluation points in $\mathbb F_4$ such that exactly nine of the twenty-seven unit
multiplier vectors put $(0,1,1)$ in the degree-below-two binary intersection code. None put
$(0,0,1)$ in that code. Thus the free multiplier at a zero position matters, but two zero
positions force the evaluating polynomial to vanish identically.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.12, p. 106. Part (3) asks for an upper bound, not
this example. Here enumeration over the field of order four gives exactly nine of 27 multiplier
choices for (0,1,1) and none for (0,0,1). -/
public theorem sharp_count_over_four : ∃ α : Fin 3 → GaloisField 2 2,
    Function.Injective α ∧
    Nat.card {v : Fin 3 → (GaloisField 2 2)ˣ // ![0, 1, 1] ∈ binaryCode α 2 v} = 9 ∧
    ∀ v, ![0, 0, 1] ∉ binaryCode α 2 v := by
  classical
  have hK : Nat.card K = 4 := GaloisField.card 2 2 (by decide)
  have hu : Nat.card Kˣ = 3 := by rw [Nat.card_units, hK]
  have : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp (by rw [hu]; decide)
  obtain ⟨w, hw⟩ := exists_ne (1 : Kˣ)
  have hw' : (w : K) ≠ 1 := fun h ↦ hw (Units.ext h)
  let α : Fin 3 → K := ![0, 1, w]
  have hα : Function.Injective α := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [α, Ne.symm w.ne_zero, Ne.symm hw']
  let c : Fin 3 → ZMod 2 := ![0, 1, 1]
  have hc : c ≠ 0 := by decide +revert +kernel
  have hupper := (compatible_multiplier_count hα (by decide : 2 ≤ 3) hc).1
  have hzero := (compatible_multiplier_count hα (by decide : 2 ≤ 3)
    (by decide : (![0, 0, 1] : Fin 3 → ZMod 2) ≠ 0)).2
  refine ⟨α, hα, le_antisymm (by simpa only [hK, show (4 - 1) ^ 2 = 9 by decide] using hupper) ?_,
    hzero (by decide +kernel)⟩
  let sol := {v : Fin 3 → Kˣ // c ∈ binaryCode α 2 v}
  let lift (p : Kˣ × Kˣ) : Fin 3 → Kˣ := ![p.1, p.2⁻¹, (p.2 * w)⁻¹]
  have valid (p : Kˣ × Kˣ) : c ∈ binaryCode α 2 (lift p) := by
    apply mem_binaryCode.mpr
    refine ⟨C (p.2 : K) * X, ?_, ?_⟩
    · rw [degree_C_mul_X p.2.ne_zero]; decide
    · intro i
      fin_cases i <;> simp [α, c, lift, mul_assoc]
  let enc (p : Kˣ × Kˣ) : sol := ⟨lift p, valid p⟩
  have hi : Function.Injective enc := by
    intro p p' h
    exact Prod.ext (congrArg (fun v : sol ↦ v.val 0) h)
      (inv_injective (congrArg (fun v : sol ↦ v.val 1) h))
  have hlow := Nat.card_le_card_of_injective enc hi
  simpa only [Nat.card_prod, hu, show 3 * 3 = 9 by decide] using hlow

-- At length three over F₄ and cutoff one, even the source's unsharpened volume test holds:
-- the four binary words of weight at most one are fewer than 3² multiplier classes.
example {α : Fin 3 → K} (hα : Function.Injective α) :
    ∃ v : Fin 3 → Kˣ, (2 : ℕ∞) ≤ (binaryCode α 1 v).minDist := by
  apply exists_multiplier_minDist hα (by decide) (by decide)
  rw [GaloisField.card 2 2 (by decide)]
  decide

end CSLibExtTest.Coding.AlternantMultiplierCount
