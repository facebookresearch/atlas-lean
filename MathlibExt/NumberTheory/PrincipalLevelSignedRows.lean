/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# Signed primitive bottom rows at a prescribed principal level

## References

* J. S. Milne, *Modular Functions and Modular Forms*, §§4.28–4.36.
-/

open scoped MatrixGroups
open Matrix Matrix.SpecialLinearGroup ModularGroup
namespace CongruenceSubgroup

/-- **Primitive signed bottom rows in a prescribed principal-level translate.**
Fix an integer $N\ge3$ and $\sigma\in\mathrm{SL}_2(\mathbb Z)$. An integer pair $(c,d)$ is the
bottom row of a matrix in $\mathrm{SL}_2(\mathbb Z)$ congruent entrywise to $\sigma$ modulo $N$
exactly when $c$ and $d$ are coprime and congruent modulo $N$ to the bottom row of $\sigma$. Two
such matrices with the same bottom row differ by left multiplication by $T^{Nk}$ for exactly one
integer $k$, where $T=\begin{pmatrix}1&1\\0&1\end{pmatrix}$. No sign normalization is made.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf), v1.31, §4, pp. 61, 65–66 (restricted Eisenstein summation). The unique integral translation parameter is made explicit here. -/
public theorem principal_level_cusp_bottom_row_parameterization (N : ℕ) (hN : 3 ≤ N)
    (σ : SL(2, ℤ)) (c d : ℤ) :
    let lifts := fun A : SL(2, ℤ) => (∀ i j, A i j ≡ σ i j [ZMOD N]) ∧ A 1 0=c ∧ A 1 1=d
    ((∃ A, lifts A) ↔ IsCoprime c d ∧ c≡σ 1 0 [ZMOD N] ∧ d≡σ 1 1 [ZMOD N]) ∧
      ∀ A B, lifts A → lifts B → ∃! k : ℤ, B=T^((N:ℤ)*k)*A := by
  intro lifts
  have det (A : SL(2,ℤ)) : A 0 0*A 1 1-A 0 1*A 1 0=1 := by simpa only [det_fin_two] using A.det_coe
  have nz : (N:ℤ)≠0 := by omega
  constructor
  · constructor
    · rintro ⟨A,h,ac,ad⟩; refine ⟨⟨-A 0 1,A 0 0,?_⟩,ac ▸ h 1 0,ad ▸ h 1 1⟩
      rw [←ac,←ad]; linear_combination det A
    · rintro ⟨⟨u,v,bez⟩,hc,hd⟩
      have e : (N:ℤ) ∣ (σ 0 0*d-σ 0 1*c)-1 := Int.modEq_zero_iff_dvd.mp (by
        have H := ((hd.mul_left (σ 0 0)).sub (hc.mul_left (σ 0 1))).sub_right 1
        rwa [det σ,sub_self] at H)
      obtain ⟨m,hm⟩ := e
      let A : SL(2,ℤ) := ⟨!![σ 0 0-N*m*v,σ 0 1+N*m*u;c,d],by
        simp only [det_fin_two,of_apply,cons_val',cons_val_zero,cons_val_one,cons_val_fin_one]
        linear_combination hm-(N:ℤ)*m*bez⟩
      refine ⟨A,?_,rfl,rfl⟩; intro i j; fin_cases i <;> fin_cases j
      · change σ 0 0-N*m*v ≡ σ 0 0 [ZMOD N]; apply Int.modEq_iff_dvd.mpr; exact ⟨m*v,by ring⟩
      · change σ 0 1+N*m*u ≡ σ 0 1 [ZMOD N]; apply Int.modEq_iff_dvd.mpr; exact ⟨-m*u,by ring⟩
      · exact hc
      · exact hd
  · intro A B hA hB; obtain ⟨a,ac,ad⟩ := hA; obtain ⟨b,bc,bd⟩ := hB
    let l := B 0 1*A 0 0-B 0 0*A 0 1
    have da := det A; have db := det B; rw [ac,ad] at da; rw [bc,bd] at db
    have e : (N:ℤ)∣l := by
      have H := (((b 0 1).trans (a 0 1).symm).mul_right (A 0 0)).sub
        (((b 0 0).trans (a 0 0).symm).mul_right (A 0 1))
      apply Int.modEq_zero_iff_dvd.mp; simpa [l,mul_comm] using H
    obtain ⟨k,hk⟩ := e
    have m (j : ℤ) : B=T^((N:ℤ)*j)*A ↔ (N:ℤ)*j=l := by
      constructor
      · intro H; dsimp [l]; rw [H]
        simp [coe_T_zpow,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,ac,ad]
        linear_combination -(N:ℤ)*j*da
      · intro h; apply Subtype.ext; apply Matrix.ext; intro i v
        fin_cases i <;> fin_cases v <;>
          simp [coe_T_zpow,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,
            ac,ad,bc,bd,h,l]
        · linear_combination -(B 0 0)*da+(A 0 0)*db
        · linear_combination -(B 0 1)*da+(A 0 1)*db
    refine ⟨k,(m k).mpr hk.symm,?_⟩; intro j hj
    exact mul_left_cancel₀ nz ((m j).mp hj |>.trans hk)

end CongruenceSubgroup
