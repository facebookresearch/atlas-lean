/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GeneralizedTau
import Mathlib.Tactic

/-!
# The twelfth coefficient of the normalized modular discriminant

## References

* J. S. Milne, *Modular Functions and Modular Forms*, version 1.31, pp. 57–58.
-/

namespace MetaMathlibExt
open PowerSeries Finset

private noncomputable def jet (f : PowerSeries ℤ) (i : Fin 12) : ℤ := coeff i.val f
private def conv (a b : Fin 12 → ℤ) (i : Fin 12) : ℤ :=
  ∑ j ∈ range (i.val+1), a ⟨j % 12, Nat.mod_lt _ (by decide)⟩ *
    b ⟨(i.val-j) % 12, Nat.mod_lt _ (by decide)⟩
private lemma jet_mul (f g : PowerSeries ℤ) : jet (f*g) = conv (jet f) (jet g) := by
  funext i; simp only [conv,jet,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl; intro j hj; have hi := i.isLt; have hj' := mem_range.mp hj
  simp only [Nat.mod_eq_of_lt (by omega : j<12),
    Nat.mod_eq_of_lt (by omega : i.val-j<12)]

private def a₁ : Fin 12 → ℤ := ![1,-1,-1,0,0,1,0,1,0,0,0,0]
private def a₂ : Fin 12 → ℤ := ![1,-2,-1,2,1,2,-2,0,-2,-2,1,0]
private def a₄ : Fin 12 → ℤ := ![1,-4,2,8,-5,-4,-10,8,9,0,14,-16]
private def a₈ : Fin 12 → ℤ := ![1,-8,20,0,-70,64,56,0,-125,-160,308,0]
private def a₁₆ : Fin 12 → ℤ := ![1,-16,104,-320,260,1248,-3712,1664,6890,-7280,-5568,-4160]

private lemma firstJet : jet (pentagonalSeries ℤ) = a₁ := by
  funext i; unfold jet
  by_cases h : i.val ∈ Set.range pentagonal
  · obtain ⟨k,hk⟩ := h
    have hi := i.isLt
    have hhi : k<3 := by
      by_contra! h
      have hh := pentagonal_strictMonoOn.monotoneOn (show 3 ∈ Set.Ici (0:ℤ) by decide)
        (show k ∈ Set.Ici (0:ℤ) by simpa using le_trans (by decide : (0:ℤ) ≤ 3) h) h
      rw [hk, show pentagonal 3=12 by norm_num [pentagonal_def]] at hh; omega
    have hlo : -3<k := by
      by_contra! h
      have hh := pentagonal_strictAntiOn.antitoneOn
        (show k ∈ Set.Iic (0:ℤ) from le_trans h (by decide))
        (show (-3:ℤ) ∈ Set.Iic (0:ℤ) by decide) h
      rw [hk,show pentagonal (-3)=15 by norm_num [pentagonal_def]] at hh; omega
    rw [←hk,coeff_pentagonalSeries_pentagonal]
    interval_cases k <;> fin_cases i <;> norm_num [pentagonal_def] at hk <;>
      norm_num [a₁,Int.negOnePow]
  · rw [coeff_pentagonalSeries_eq_zero ℤ h]; fin_cases i <;>
      first
      | rfl
      | exact (h ⟨0,by rw [pentagonal_def]; decide +kernel⟩).elim
      | exact (h ⟨1,by rw [pentagonal_def]; decide +kernel⟩).elim
      | exact (h ⟨-1,by rw [pentagonal_def]; decide +kernel⟩).elim
      | exact (h ⟨2,by rw [pentagonal_def]; decide +kernel⟩).elim
      | exact (h ⟨-2,by rw [pentagonal_def]; decide +kernel⟩).elim

/-- **The twelfth Fourier coefficient of the normalized discriminant.**
In the integral power series $q\prod_{m\ge1}(1-q^m)^{24}$, the coefficient of $q^{12}$ is
$-370944$. This is Ramanujan's $\tau(12)$; the power series has first coefficient one,
rather than the lattice-discriminant scaling.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), version 1.31 (2017), p. 58, immediately after Theorem 4.21, gives this value for the normalized product. -/
public theorem discriminant_product_tau_twelve : generalizedTau 24 12 = -370944 := by
  rw [show (24:ℤ) = ((24:ℕ):ℤ) by decide,generalizedTau_natCast,coeff_succ_X_mul]
  let P := pentagonalSeries ℤ
  have square (n : ℕ) : jet (P^(n+n)) = conv (jet (P^n)) (jet (P^n)) := by rw [pow_add,jet_mul]
  have h₂ : jet (P^2) = a₂ := by
    rw [show P^2=P*P by ring,jet_mul,show jet P=a₁ from firstJet]; decide +kernel
  have h₄ : jet (P^4) = a₄ := by rw [square 2,h₂]; decide +kernel
  have h₈ : jet (P^8) = a₈ := by rw [square 4,h₄]; decide +kernel
  have h₁₆ : jet (P^16) = a₁₆ := by rw [square 8,h₈]; decide +kernel
  change jet (P^(16+8)) 11 = _
  rw [pow_add,jet_mul,h₁₆,h₈]; decide +kernel

end MetaMathlibExt
