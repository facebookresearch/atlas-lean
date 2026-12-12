/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# A joint law from its row-omission histograms

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite sampling, pp. 24–25; §6.3.1, successive blocks and conditioning, pp. 189–190.
Vadhan uses conditional laws of successive blocks. The omission measurements and exact feasible
region are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.RowOmissionMixturePolytope
open Finset

/-- **Joint table reconstructed from candidate surviving masses.** After row $i$
is omitted the remaining column mass is its surviving fraction times its normalized
histogram. Subtract this vector from the original column marginal to obtain the omitted row.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite sampling, pp. 24–25; §6.3.1, successive blocks and conditioning, pp. 189–190.
Vadhan conditions finite joint laws on observations. The reconstruction from all row deletions is
defined here. -/
def restore {I J : Type*} (m : J → ℝ) (D : I → J → ℝ) (s : I → ℝ) i j := m j-s i*D i j

/-- **An omission table fits exactly a clipped affine region of surviving masses.**
Assume the supplied column marginal and every reported column law are normalized finite
probability vectors. Require the mass of each omitted row and the remaining fraction both
to be positive. A remaining-mass vector gives a joint table precisely when its scaled
reported cells lie below the original columns and its mixture of rows equals the column
law times one less than the number of rows. Solutions based at any fit differ exactly by
null directions of that mixture respecting the interval and cell bounds. Distinct feasible
vectors always reconstruct distinct tables.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, finite sampling, pp. 24–25; §6.3.1, successive blocks and conditioning, pp. 189–190.
Vadhan uses conditional block distributions. The simultaneous row-omission fit and null-direction
criterion are proved here. -/
theorem region {I J : Type*} [Fintype I] [Fintype J] (m : J → ℝ) (D : I → J → ℝ)
    (cols : (∑ j, m j) = 1) (rows : ∀ i, (∑ j, D i j) = 1) :
    let poly := fun (s : I → ℝ) ↦ (∀ i,0 < s i ∧ s i < 1) ∧ (∀ i j,s i*D i j ≤ m j) ∧
      ∀ j,(∑ i,s i*D i j)=((Fintype.card I:ℝ)-1)*m j
    let fits := fun (T : I → J → ℝ) (s : I → ℝ) ↦ (∀ i,0 < s i ∧ s i < 1) ∧
      (∀ i j,0 ≤ T i j) ∧ (∀ j,(∑ i,T i j)=m j) ∧ (∀ i,(∑ j,T i j)=1-s i) ∧
      ∀ i j,(m j-T i j)/s i=D i j
    (∀ T s,fits T s ↔ poly s ∧ T=restore m D s) ∧ Function.Injective (restore m D) ∧
      ∀ s,poly s → ((∀ u,poly u → u=s) ↔ ∀ h : I → ℝ,
        (∀ i,0 < s i+h i ∧ s i+h i < 1) → (∀ i j,(s i+h i)*D i j ≤ m j) →
        (∀ j,(∑ i,h i*D i j)=0) → ∀ i,h i=0) := by
  intro poly fits
  have row (s : I → ℝ) i : (∑ j,restore m D s i j)=1-s i := by
    dsimp [restore]; rw [sum_sub_distrib,← mul_sum,cols,rows,mul_one]
  have col (s : I → ℝ) j : (∑ i,restore m D s i j)=(Fintype.card I:ℝ)*m j-∑ i,s i*D i j := by
    dsimp [restore]; rw [sum_sub_distrib]; simp
  constructor
  · intro T s; constructor
    · rintro ⟨inner,nn,cs,_,data⟩
      have eq : T=restore m D s := by
        funext i j; have h := (div_eq_iff (inner i).1.ne').mp (data i j); dsimp [restore]; linarith
      subst T; refine ⟨⟨inner,fun i j ↦ sub_nonneg.mp (nn i j),?_⟩,rfl⟩
      intro j; have h := cs j; rw [col] at h; linarith only [h]
    · rintro ⟨⟨inner,bd,lin⟩,rfl⟩; refine ⟨inner,fun i j ↦ sub_nonneg.mpr (bd i j),?_,row s,?_⟩
      · intro j; rw [col,lin]; ring
      · intro i j; dsimp [restore]; field_simp [(inner i).1.ne']; ring
  constructor
  · intro s t eq; funext i; have h := congrArg (fun T : I → J → ℝ ↦ ∑ j,T i j) eq
    change (∑ j,restore m D s i j)=(∑ j,restore m D t i j) at h
    rw [row,row] at h; linarith only [h]
  · intro s fit; constructor
    · intro uniq h box bd null; let u := fun i ↦ s i+h i
      have eq := uniq u ⟨box,bd,fun j ↦ by
        dsimp only [u]; simp_rw [add_mul,sum_add_distrib,null,add_zero,fit.2.2]⟩
      intro i; have z := congrFun eq i; change s i+h i=s i at z; linarith
    · intro test u ok; let h := fun i ↦ u i-s i; have val i : s i+h i=u i := by dsimp [h]; ring
      have z := test h (fun i ↦ val i ▸ ok.1 i) (fun i j ↦ val i ▸ ok.2.1 i j) (fun j ↦ by
        dsimp [h]; simp_rw [sub_mul,sum_sub_distrib,ok.2.2,fit.2.2,sub_self])
      exact funext fun i ↦ sub_eq_zero.mp (z i)

end MathlibExt.Probability.RowOmissionMixturePolytope
