/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PolynomialAlmostPairwise
import Mathlib.Tactic

open InformationTheory.PolynomialAlmostPairwise Finset Polynomial

namespace MathlibExtTest.InformationTheory.PolynomialAlmostPairwise

/-- **A padded three-bit pair with nonuniform joint law.** Label the four-element field by
two bits in any order. Use two blocks for each of the inputs $000,001$, padding the last
block by one false bit. Their polynomials agree at zero and nowhere else. Keeping one output
bit gives 32 of the 64 seeds for a fixed marginal, 20 for the false-false pair, and 12 for
false-true. Thus the diagonal exceeds the independent count 16 by a factor of $5/4$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.4(1), pp. 74–75; asks for approximate, not exact, pairwise independence. Here a
padded F₄ example gives diagonal count 20 and off-diagonal count 12 out of 64 seeds. -/
public theorem padded_pair (φ : GaloisField 2 2 ≃ (Fin 2 → Bool)) :
    let x := fun _ : Fin 3 ↦ false
    let x' := (![false,false,true] : Fin 3 → Bool)
    let H := InformationTheory.PolynomialAlmostPairwise.hash (m := 1) (w := 1) φ 2 (n := 3)
    let y := fun _ : Fin 1 ↦ false
    let z := fun _ : Fin 1 ↦ true
    (univ.filter fun u ↦ H u x = y).card = 32 ∧
      (univ.filter fun u ↦ H u x = y ∧ H u x' = y).card = 20 ∧
      (univ.filter fun u ↦ H u x = y ∧ H u x' = z).card = 12 := by
  classical
  intro x x' H y z
  let := Fintype.ofFinite (GaloisField 2 2)
  have hF : Fintype.card (GaloisField 2 2) = 4 :=
    Fintype.card_eq_nat_card.trans (GaloisField.card 2 2 (by decide))
  have hx : x ≠ x' := fun he ↦ (by decide : false ≠ true) (congrFun he 2)
  have hy : y ≠ z := fun he ↦ (by decide : false ≠ true) (congrFun he 0)
  let C := univ.filter fun a : GaloisField 2 2 ↦ (message (m := 1) (w := 1) φ 2 x).eval a =
    (message (m := 1) (w := 1) φ 2 x').eval a
  have hz : (0 : GaloisField 2 2) ∈ C := by
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [message_eval, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, mul_one,
      pow_one, mul_zero, add_zero]
    apply congrArg φ.symm
    funext j; fin_cases j <;> rfl
  have h₁ := counts (m := 1) (w := 1) φ (by decide : 3 ≤ 2 * (1 + 1)) hx y y
  have h₂ := counts (m := 1) (w := 1) φ (by decide : 3 ≤ 2 * (1 + 1)) hx y z
  have hc : C.card = 1 := by
    have hpos := card_pos.mpr (show C.Nonempty from ⟨0, hz⟩)
    have hlt : C.card < 2 := h₁.1
    omega
  have hd := h₁.2.2
  have ho := h₂.2.2
  change _ = C.card * _ + (Fintype.card (GaloisField 2 2) - C.card) * _ at hd ho
  simp only [eq_self, ite_true, hc, hF] at hd
  simp only [hy, ite_false, hc, hF] at ho
  exact ⟨h₁.2.1.trans (by rw [hF]; norm_num), hd, ho⟩

end MathlibExtTest.InformationTheory.PolynomialAlmostPairwise
