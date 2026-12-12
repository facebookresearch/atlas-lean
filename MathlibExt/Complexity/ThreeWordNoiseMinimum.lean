/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube

private theorem tangent (q : ℝ) (pos : 0 < q) (sub : q < 1) (m : ℕ) :
    let d := q^(m+1)-q^m
    ∀ j : ℕ, q^m+((j:ℝ)-m)*d≤q^j ∧
      (q^m+((j:ℝ)-m)*d=q^j ↔ j=m ∨ j=m+1) := by
  intro d
  let F := fun j : ℕ => q^j-(q^m+((j:ℝ)-m)*d)
  have step j : F (j+1)-F j=(q^m-q^j)*(1-q) := by
    dsimp only [F,d]; push_cast; rw [pow_succ,pow_succ]; ring
  have anchor : F m=0 := by simp [F]
  have other : F (m+1)=0 := by dsimp only [F,d]; push_cast; ring
  have rise j (h : m<j) : F j<F (j+1) := by
    have z := mul_pos (sub_pos.mpr (pow_lt_pow_right_of_lt_one₀ pos sub h))
      (sub_pos.mpr sub)
    linarith only [step j,z]
  have fall j (h : j<m) : F (j+1)<F j := by
    have z := mul_neg_of_neg_of_pos (sub_neg.mpr (pow_lt_pow_right_of_lt_one₀ pos sub h))
      (sub_pos.mpr sub)
    linarith only [step j,z]
  intro j
  have left j (h : j<m) : 0<F j := by
    induction g : m-j using Nat.strong_induction_on generalizing j with
    | ind g ih =>
      have fin := fall j h
      by_cases eq : j+1=m
      · rwa [eq,anchor] at fin
      · exact (ih (m-(j+1)) (by omega) (j+1) (by omega) rfl).trans fin
  have right j (h : m+1<j) : 0<F j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have lt := rise j (by omega)
      by_cases eq : j=m+1
      · subst j; rwa [other] at lt
      · exact (ih (by omega)).trans lt
  rcases lt_trichotomy j m with h|rfl|h
  · have lt := left _ h; dsimp only [F] at lt
    exact ⟨by linarith,by constructor <;> intro e <;> first | linarith | omega⟩
  · simp
  · by_cases eq : j=m+1
    · subst j; have e := sub_eq_zero.mp other; exact ⟨e.symm.le,by simp [e]⟩
    · have gt := right j (by omega); dsimp only [F] at gt
      exact ⟨by linarith,by constructor <;> intro e <;> first | linarith | omega⟩

/-- **Minimum pair energy for three binary words under positive cube noise.**
Write $a,b,c$ for the counts of columns where just the first, second, or third word
is the minority; all other columns are constant. The three pair distances are their
pair sums. For a mismatch factor $0<q<1$, the off-diagonal return weight, up to a
common factor, is the sum of $q$ to those distances. In dimension $n\ge2$ this sum
is smallest exactly when no column is constant and every distance equals either
$\lfloor2n/3\rfloor$ or its successor. Balanced minority counts attain the formula
at every such noise parameter, with three distinct words.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.27, p. 63, asks which triples of accepting inputs maximize
total influence. The positive-noise pair-energy optimum is proved here. -/
theorem three_word_noise_minimum (n : ℕ) (dim : 2 ≤ n) (q : ℝ) (pq : 0 < q) (uq : q < 1) :
    let m := 2*n/3
    let v := 2*n%3
    let H := fun a b c : ℕ => q^(a+b)+q^(b+c)+q^(c+a)
    let low := (3-(v:ℝ))*q^m+v*q^(m+1)
    (∀ a b c,a+b+c≤n → low≤H a b c ∧ (H a b c=low ↔ a+b+c=n ∧
      (a+b=m ∨ a+b=m+1) ∧ (b+c=m ∨ b+c=m+1) ∧ (c+a=m ∨ c+a=m+1))) ∧
      ∃ a b c : ℕ,a+b+c=n ∧ 0<a+b ∧ 0<b+c ∧ 0<c+a ∧ H a b c=low := by
  intro m v H low
  let d := q^(m+1)-q^m
  have neg : d<0 := by
    dsimp only [d]; rw [pow_succ]; nlinarith only [mul_pos (pow_pos pq m) (sub_pos.mpr uq)]
  let L := fun j : ℕ => q^m+((j:ℝ)-m)*d
  have t j : L j≤q^j ∧ (L j=q^j ↔ j=m ∨ j=m+1) := tangent q pq uq m j
  have mv : (3:ℝ)*m+v=2*n := by exact_mod_cast (show 3*m+v=2*n by dsimp only [m,v]; omega)
  have char a b c (size : a+b+c≤n) : low≤H a b c ∧ (H a b c=low ↔ a+b+c=n ∧
      (a+b=m ∨ a+b=m+1) ∧ (b+c=m ∨ b+c=m+1) ∧ (c+a=m ∨ c+a=m+1)) := by
    have sum : L (a+b)+L (b+c)+L (c+a)-low=2*((a:ℝ)+b+c-n)*d := by
      dsimp only [L,low]; push_cast; dsimp only [d]; linear_combination -(q^(m+1)-q^m)*mv
    have le : (a:ℝ)+b+c≤n := by exact_mod_cast size
    have nn := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr le) neg.le
    dsimp only [H]; refine ⟨by linarith only [sum,nn,(t (a+b)).1,(t (b+c)).1,(t (c+a)).1],?_⟩
    constructor
    · intro eq; have zero : ((a:ℝ)+b+c-n)*d=0 := by
        linarith only [sum,nn,eq,(t (a+b)).1,(t (b+c)).1,(t (c+a)).1]
      have full := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right neg.ne)
      refine ⟨by exact_mod_cast full,?_⟩
      exact ⟨(t _).2.mp (by linarith only [eq,sum,zero,(t (a+b)).1,(t (b+c)).1,(t (c+a)).1]),
        (t _).2.mp (by linarith only [eq,sum,zero,(t (a+b)).1,(t (b+c)).1,(t (c+a)).1]),
        (t _).2.mp (by linarith only [eq,sum,zero,(t (a+b)).1,(t (b+c)).1,(t (c+a)).1])⟩
    · rintro ⟨full,x,y,z⟩; have f : (a:ℝ)+b+c=n := by exact_mod_cast full
      rw [f,sub_self,mul_zero,zero_mul] at sum
      linarith only [sum,(t _).2.mpr x,(t _).2.mpr y,(t _).2.mpr z]
  refine ⟨char,n/3,(n+1)/3,(n+2)/3,by omega,by omega,by omega,by omega,?_⟩
  apply (char _ _ _ (by omega)).2.mpr; dsimp only [m]; omega

end BooleanCube
