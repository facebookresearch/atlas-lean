/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Peak-mass inversion from single-label exclusions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan bounds individual atom probabilities to define min-entropy.
These posterior peak measurements omit the identity of the maximizing atom.
-/

@[expose] public section
namespace MathlibExt.Probability.LeaveOneMinentropyPeakRivals
open Finset

/-- **Peak of the surviving normalized law after a named label is removed.**
For a strictly positive source let $o$ be its unique largest atom and $s$ its
runner-up. Deleting $o$ exposes the runner-up; any other deletion leaves the
top atom. Only its conditional probability is read, not the peak label or the
mass retained. This score is the exponential of minus the conditional
min-entropy in natural-log units.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan defines sources by the size of their largest atom. We
measure the peak after each single-label exclusion without reporting its location. -/
noncomputable def deck {I : Type*} [DecidableEq I] (p : I → ℝ) (o s i : I) :=
  (if i=o then p s else p o)/(1-p i)

private theorem twoRoots (a b c x y z : ℝ) (pa : a ≠ 0)
    (e : a * x ^ 2 + b * x + c = 0) (f : a * y ^ 2 + b * y + c = 0)
    (g : a * z ^ 2 + b * z + c = 0) : x = y ∨ x = z ∨ y = z := by
  by_contra! ne
  have h (u v : ℝ) (n : u≠v) (p : a*u^2+b*u+c=0) (q : a*v^2+b*v+c=0) : a*(u+v)+b=0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr n); linear_combination p-q
  have l := h x y ne.1 e f; have r := h x z ne.2.1 e g
  exact ne.2.2 (mul_left_cancel₀ pa (by linear_combination l-r))

/-- **An anonymous exclusion deck allows at most two different original peak masses.**
On a finite roster of at least three labels, every reported conditional peak
is strictly between zero and one. Take a label with largest reading $h$.
Each admissible positive normalized law has a unique top atom and a distinct
runner-up, strictly ahead of all remaining atoms. For a proposed top label,
its mass is fixed by $h$ and its own reading. Every other mass is fixed as
well. Across all such fits the original peak is a root of one common quadratic,
so there are at most two distinct peak values. Both can occur on three labels,
with no ties in either ranking and no zero masses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, Definition 6.9, p. 173. Vadhan uses the maximum atom to quantify a weak source. This
table loses the identity of the winning atom after an exclusion. -/
theorem peaks {I : Type*} [Fintype I] [DecidableEq I] (y : I → ℝ) (z : I)
    (many : 3 ≤ Fintype.card I) (yr : ∀ i, y i ∈ Set.Ioo (0 : ℝ) 1) (largest : ∀ i, y i ≤ y z) :
    let fits := fun (p : I → ℝ) o s ↦ o≠s ∧ (∀ i,0<p i) ∧ (∑ i,p i)=1 ∧ p s<p o ∧
      (∀ i,i≠o → i≠s → p i<p s) ∧ ∀ i,deck p o s i=y i
    let h := y z; let T := ∑ i,1/y i; let b : ℝ := Fintype.card I-2
    (∀ p o s,fits p o s → y s=h ∧ p o=h*(1-y o)/(1-h*y o) ∧
      (∀ i,i≠o → p i=1-p o/y i) ∧ (T-1-h)*(p o)^2+(h-h*(T-1)-b)*p o+h*b=0) ∧
    (∀ p o s q O S w k l,fits p o s → fits q O S → fits w k l → p o=q O ∨ p o=w k ∨ q O=w k) ∧
    (let p : Fin 3 → ℝ := ![1/6,1/3,1/2]; let q : Fin 3 → ℝ := ![6/11,3/11,2/11]
     p 2≠q 0 ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ ∀ i,deck p 2 1 i=deck q 0 1 i) := by
  classical
  intro fits h T b
  have formula (p : I → ℝ) (o s : I) (hf : fits p o s) : y s=h ∧ p o=h*(1-y o)/(1-h*y o) ∧
      (∀ i,i≠o → p i=1-p o/y i) ∧ (T-1-h)*(p o)^2+(h-h*(T-1)-b)*p o+h*b=0 := by
    obtain ⟨os,pos,one,top,runner,reads⟩ := hf
    let U := (univ : Finset I).erase o
    have off i (ne : i≠o) : p o=y i*(1-p i) := by
      have e := reads i; simp only [deck,ite_eq_right ne] at e
      have d : 1-p i≠0 := fun n ↦ by rw [n,div_zero] at e; exact (yr i).1.ne e
      exact (div_eq_iff d).mp e
    have main : p s=y o*(1-p o) := by
      have e := reads o; simp only [deck,ite_true] at e
      have d : 1-p o≠0 := fun n ↦ by rw [n,div_zero] at e; exact (yr o).1.ne e
      exact (div_eq_iff d).mp e
    have small : p s+p o<1 := by
      have existsThird : ∃ i,i≠o ∧ i≠s := by
        by_contra! no; have eq : ({o,s}:Finset I)=univ := eq_univ_of_forall fun i ↦ by
          by_cases e : i=o
          · simp [e]
          · simp [no i e]
        have c := card_insert_le o ({s}:Finset I); rw [eq,card_univ,card_singleton] at c; omega
      obtain ⟨i,l,r⟩ := existsThird
      have e := sum_le_sum_of_subset_of_nonneg (f := p) (subset_univ ({i,o,s} : Finset I))
        (fun j _ _ ↦ (pos j).le)
      rw [sum_insert (by simp [l,r]),sum_pair os,one] at e; linarith only [e,pos i]
    have ys := off s (Ne.symm os); have high : ∀ i,y i≤y s := by
      intro i; by_cases i0 : i=o
      · subst i; have h1 : 0<1-p o := by linarith only [small,pos s]
        apply (le_of_mul_le_mul_right _ h1); rw [main.symm]
        apply (le_of_mul_le_mul_right _ (show 0 < 1-p s by linarith [small,pos o]))
        have e := mul_nonneg (sub_nonneg.mpr top.le) (show 0 ≤ 1-p o-p s by linarith only [small])
        have k := congrArg (fun u : ℝ ↦ (1-p o)*u) ys
        nlinarith only [e,k]
      · by_cases i1 : i=s
        · rw [i1]
        have a := runner i i0 i1; have e := off i i0; have po : 0<1-p s := by linarith [small,pos o]
        apply (le_of_mul_le_mul_right _ po)
        nlinarith only [ys,e,mul_nonneg (yr i).1.le (sub_nonneg.mpr a.le)]
    have win : y s=h := le_antisymm (largest s) (high z); rw [win] at ys
    have inv i (ne : i ≠ o) : p i = 1-p o/y i := by
      have e := off i ne; field_simp [(yr i).1.ne']; linear_combination e
    have normEq : (∑ i∈U,(1-p o/y i))+p o=1 := by
      have eq := sum_congr (s₁:=U) rfl (fun i hi ↦ inv i (ne_of_mem_erase hi))
      rw [←eq]; exact (sum_erase_add univ p (mem_univ o)).trans one
    have all : (∑ i∈U,1/y i)+1/y o=T := sum_erase_add univ _ (mem_univ o)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at normEq
    simp_rw [div_eq_mul_one_div (p o)] at normEq; rw [←mul_sum,mul_one] at normEq
    have count : (U.card : ℝ) = (Fintype.card I : ℝ)-1 := by
      dsimp [U]; rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (by omega)]; norm_num
    rw [count] at normEq
    have yy : 0 < 1-h*y o := by
      dsimp [h]; nlinarith only [mul_pos (yr o).1 (sub_pos.mpr (yr z).2),(yr o).2]
    refine ⟨win,(eq_div_iff yy.ne').mpr (by linear_combination ys-h*main),inv,?_⟩
    have balance : p o=(p o*(T-1)-b)*y o := by
      dsimp [b]; have e := congrArg (fun u : ℝ ↦ p o*u) all
      field_simp [(yr o).1.ne'] at e; linear_combination e+y o*normEq
    have relation : h-p o=h*y o*(1-p o) := by linear_combination h*main-ys
    linear_combination -(p o*(T-1)-b)*relation+h*(1-p o)*balance
  refine ⟨formula,?_,?_⟩
  · intro p o s q O S w k l hp hq hw; apply twoRoots (T-1-h) (h-h*(T-1)-b) (h*b)
    · have term i : (1 : ℝ) ≤ 1/y i := (one_le_div (yr i).1).mpr (yr i).2.le
      have e := sum_le_sum (s := (univ : Finset I)) (fun i _ ↦ term i)
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at e; change (Fintype.card I:ℝ)≤T at e
      have n : (3:ℝ)≤Fintype.card I := by exact_mod_cast many
      dsimp only [h]; linarith only [e,n,(yr z).2]
    · exact (formula _ _ _ hp).2.2.2
    · exact (formula _ _ _ hq).2.2.2
    · exact (formula _ _ _ hw).2.2.2
  · intro p q; constructor
    · norm_num [p,q]
    · refine ⟨by norm_num [p,Fin.sum_univ_succ],by norm_num [q,Fin.sum_univ_succ],?_⟩
      intro i; fin_cases i <;> norm_num [deck,p,q]

end MathlibExt.Probability.LeaveOneMinentropyPeakRivals
