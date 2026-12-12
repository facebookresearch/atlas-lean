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
# Source midpoint under an attenuated two-draw contrast

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, pp. 24–25; §6.1.1, statistical difference, p. 169. Vadhan compares
event masses and draws independent samples. The signed two-draw measurement, midpoint inverse and
gain region are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.AttenuatedTwinDrawContrast
open Finset

/-- **Attenuated contrast between ordered two-draw masses.** Within each source
both draws are independent. Apply the same positive gain to the difference for every ordered
pair of labels. This is a signed measurement rather than a probability distribution.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, pp. 24–25; §6.1.1, statistical difference, p. 169. Vadhan compares
event probabilities and samples independently. The signed table with one unknown gain is defined
here. -/
def table {I : Type*} (p q : I → ℝ) (g : ℝ) (i j : I) := g*(p i*p j-q i*q j)

/-- **The midpoint survives unknown gain but the separation runs over an explicit interval.**
For two normalized nonnegative finite laws and positive gain choose a label with different
source probabilities. The row sums identify the scaled separation, while that label's row
and diagonal fix the sum of both laws. For any proposed positive gain there are normalized
nonnegative source laws giving the same table exactly when the absolute scaled separation
at each label does not exceed the gain times its recovered sum. The pair is then unique.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, independent samples, pp. 24–25; §6.1.1, statistical difference, p. 169. Vadhan studies
statistical difference through events. The two-draw contrast, recovery of the midpoint and full
gain region are proved here. -/
theorem region {I : Type*} [Fintype I] (p q : I → ℝ) (g : ℝ) (pos : 0 < g)
    (np : (∑ i, p i) = 1) (nq : (∑ i, q i) = 1) (o : I) (diff : p o ≠ q o) :
    let T := table p q g; let D := fun i ↦ ∑ j,T i j
    let S := fun i ↦ (2*T o i-(T o o/D o)*D i)/D o
    (∀ i,S i=p i+q i) ∧ (∀ i,D i=g*(p i-q i)) ∧
      ∀ z : ℝ,0 < z → let P := fun i ↦ (S i+D i/z)/2; let Q := fun i ↦ (S i-D i/z)/2
        ((∃ u v : I → ℝ,(∀ i,0 ≤ u i ∧ 0 ≤ v i) ∧ (∑ i,u i)=1 ∧ (∑ i,v i)=1 ∧ table u v z=T) ↔
          ∀ i,|D i| ≤ z*S i) ∧ table P Q z=T ∧ (∑ i,P i)=1 ∧ (∑ i,Q i)=1 ∧
          ∀ u v : I → ℝ,(∑ i,u i)=1 → (∑ i,v i)=1 → table u v z=T → u=P ∧ v=Q := by
  intro T D S
  have row (u v : I → ℝ) (z : ℝ) (nu : (∑ i,u i)=1) (nv : (∑ i,v i)=1) i :
      (∑ j,table u v z i j)=z*(u i-v i) := by
    dsimp [table]; rw [← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum,nu,nv]; ring
  have delta i : D i=g*(p i-q i) := row p q g np nq i
  have nz : D o≠0 := by rw [delta]; exact mul_ne_zero pos.ne' (sub_ne_zero.mpr diff)
  have sumOf (u v : I → ℝ) (z : ℝ) (e : table u v z=T) (sep : ∀ i,D i=z*(u i-v i)) i :
      S i=u i+v i := by
    have t a b : T a b=z*(u a*u b-v a*v b) := congrFun (congrFun e a) b |>.symm
    have diag : T o o/D o=u o+v o := (div_eq_iff nz).mpr (by rw [t,sep]; ring)
    dsimp only [S]; rw [diag]; apply (div_eq_iff nz).mpr; rw [t,sep,sep]; ring
  have s := sumOf p q g rfl delta
  refine ⟨s,delta,?_⟩; intro z zp P Q
  have sums : (∑ i,S i)=2 ∧ (∑ i,D i)=0 := by
    constructor
    · simp_rw [s,sum_add_distrib,np,nq]; norm_num
    · simp_rw [show ∀ i,D i=g*(p i-q i) from delta,← mul_sum,sum_sub_distrib,np,nq]; ring
  have dz : (∑ i,D i/z)=0 := by rw [← sum_div,sums.2,zero_div]
  have normP : (∑ i,P i)=1 := by
    change (∑ i,((S i+D i/z)/2))=_
    rw [← sum_div,sum_add_distrib,sums.1,dz]; norm_num
  have normQ : (∑ i,Q i)=1 := by
    change (∑ i,((S i-D i/z)/2))=_
    rw [← sum_div,sum_sub_distrib,sums.1,dz]; norm_num
  have fit : table P Q z=T := by
    funext i j; dsimp only [P,Q,T,table]; rw [s,s,show D i=_ from delta i,show D j=_ from delta j]
    field_simp [zp.ne']; ring
  have unique (u v : I → ℝ) (nu : (∑ i,u i)=1) (nv : (∑ i,v i)=1) (h : table u v z=T) :
      u=P ∧ v=Q := by
    have d i : D i=z*(u i-v i) := by dsimp only [D]; rw [← h]; exact row u v z nu nv i
    have a := sumOf u v z h d
    constructor <;> funext i <;> dsimp only [P,Q] <;> rw [a,d] <;> field_simp [zp.ne'] <;> ring
  refine ⟨⟨?_,?_⟩,fit,normP,normQ,unique⟩
  · rintro ⟨u,v,nn,nu,nv,h⟩ i; obtain ⟨rfl,rfl⟩ := unique u v nu nv h
    obtain ⟨a,b⟩ := nn i; dsimp only [P,Q] at a b; apply abs_le.mpr
    constructor <;> nlinarith only [mul_nonneg a zp.le,mul_nonneg b zp.le,
      div_mul_cancel₀ (D i) zp.ne']
  · intro cond; refine ⟨P,Q,?_,normP,normQ,fit⟩; intro i; obtain ⟨a,b⟩ := abs_le.mp (cond i)
    have u : -S i ≤ D i/z := (le_div_iff₀ zp).mpr (by linarith only [a])
    have v : D i/z ≤ S i := (div_le_iff₀ zp).mpr (by linarith only [b])
    dsimp only [P,Q]; constructor <;> linarith

end MathlibExt.Probability.AttenuatedTwinDrawContrast
