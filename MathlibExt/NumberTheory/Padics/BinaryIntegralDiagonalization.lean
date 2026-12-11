/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Diagonalize binary integral forms at odd primes and exhibit the dyadic obstruction

## References

* P. Garrett, [*A Hodge-podge of Exercises*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exer.pdf), 1995, exercises 32–33, p. 4.
-/

namespace PadicInt

open Matrix

private lemma offdiag {R : Type*} [CommRing R] (a b c u v s t : R)
    (h : a * u * v + b * (u * t + s * v) + c * s * t = 0) :
    let M := !![u,v;s,t]
    (Mᵀ * !![a,b;b,c] * M).IsDiag := by
  intro M i j hij
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
    simp [M,Matrix.mul_apply,Fin.sum_univ_two]; linear_combination h

private lemma residue_unit {p : ℕ} [Fact p.Prime] (a : ℤ_[p]) :
    IsUnit a ↔ toZMod a ≠ 0 := by
  rw [← not_iff_not]; simp only [not_not]
  change a ∈ IsLocalRing.maximalIdeal _ ↔ a ∈ RingHom.ker _
  rw [ker_toZMod]

/-- **Integral diagonalization of binary forms at an odd prime.** Every symmetric binary
matrix over $\mathbb Z_p$, including a singular one, admits an integral change of basis
of unit determinant that puts it in diagonal form.

Source: posed as an exercise in P. Garrett, [*A Hodge-podge of Exercises*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exer.pdf), 1995, exercises 32–33, p. 4. The integral binary change of basis is derived here. -/
public theorem binary_integral_diagonalization {p : ℕ} [hp : Fact p.Prime] (hp₂ : p ≠ 2)
    (a b c : ℤ_[p]) : ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[p],
      IsUnit M.det ∧ (Mᵀ * !![a,b;b,c] * M).IsDiag := by
  by_cases hab : a ∣ b
  · obtain ⟨k,rfl⟩ := hab
    exact ⟨!![1,-k;0,1],by simp [det_fin_two_of],offdiag _ _ _ _ _ _ _ (by ring)⟩
  by_cases hcb : c ∣ b
  · obtain ⟨k,rfl⟩ := hcb
    exact ⟨!![0,1;1,-k],by simp [det_fin_two_of],offdiag _ _ _ _ _ _ _ (by ring)⟩
  obtain ⟨s,hs⟩ := (ValuationRing.dvd_total a b).resolve_left hab
  obtain ⟨t,ht⟩ := (ValuationRing.dvd_total c b).resolve_left hcb
  have nh (d k : ℤ_[p]) (h : d=b*k) (nd : ¬d ∣ b) : ¬IsUnit k := by
    rintro ⟨u,rfl⟩; apply nd; exact ⟨↑u⁻¹,by simp [h,mul_assoc]⟩
  have hS : toZMod s = 0 := not_ne_iff.mp (fun H ↦ nh a s hs hab ((residue_unit s).mpr H))
  have hT : toZMod t = 0 := not_ne_iff.mp (fun H ↦ nh c t ht hcb ((residue_unit t).mpr H))
  have h₂ : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact hp₂)
  have hu : IsUnit (s+2+t) := (residue_unit _).mpr (by
    simpa only [map_add,map_ofNat,hS,hT,zero_add,add_zero] using h₂)
  have div : a+2*b+c ∣ b+c := by
    obtain ⟨k,hk⟩ := (hu.dvd : s+2+t ∣ 1+t)
    exact ⟨k,by rw [hs,ht]; linear_combination b*hk⟩
  obtain ⟨k,hk⟩ := div
  refine ⟨!![1,-k;1,1-k],?_,offdiag _ _ _ _ _ _ _ ?_⟩
  · rw [det_fin_two_of,show (1 : ℤ_[p])*(1-k)-(-k)*1=1 by ring]; exact isUnit_one
  · linear_combination hk

/-- **The dyadic hyperbolic plane cannot be integrally diagonalized.** No invertible
integral change of basis over $\mathbb Z_2$ makes its two basis vectors orthogonal.

Source: posed as an exercise in P. Garrett, [*A Hodge-podge of Exercises*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exer.pdf), 1995, exercises 32–33, p. 4. This explicit obstruction is derived here by reducing the determinant modulo $2$. -/
public theorem dyadic_hyperbolic_not_diagonalizable :
    ¬∃ M : Matrix (Fin 2) (Fin 2) ℤ_[2],
      IsUnit M.det ∧ (Mᵀ * !![0,1;1,0] * M).IsDiag := by
  rintro ⟨M,hu,hd⟩
  have h := hd (show (0 : Fin 2) ≠ 1 by decide)
  have orth : M 1 0 * M 0 1 + M 0 0 * M 1 1 = 0 := by
    simpa [Matrix.mul_apply,Fin.sum_univ_two] using h
  have dz : M.det = 2 * (M 0 0 * M 1 1) := by rw [det_fin_two]; linear_combination -orth
  apply (residue_unit _).mp hu
  rw [dz,map_mul,map_ofNat]; exact zero_mul _

end PadicInt
