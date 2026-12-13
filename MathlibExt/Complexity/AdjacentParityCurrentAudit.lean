/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private theorem extendCurrent (F : ℕ → ℕ → ℝ) (a b c d : ℝ)
    (step : ∀ i j, F (i + 4) j = a * F (i + 3) j - b * F (i + 2) j + c * F (i + 1) j - d * F i j)
    (skew : ∀ i j, F i j = -F j i) (row : ∀ j, F 0 j = 0)
    (h12 : F 1 2 = 0) (h23 : F 2 3 = 0) (lost : F 1 3 ≠ 0 → a = 0 ∧ c = 0) :
    ∀ i j,F 1 3=0 ∨ (i+j)%2=1 → F i j=0 := by
  have diag i : F i i=0 := by linarith only [skew i i]
  have col i : F i 0=0 := by rw [skew,row,neg_zero]
  have h21 : F 2 1=0 := by rw [skew,h12,neg_zero]
  have h32 : F 3 2=0 := by rw [skew,h23,neg_zero]
  have result N : ∀ i j,i+j=N → F 1 3=0 ∨ (i+j)%2=1 → F i j=0 := by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      have big i j (eq : i+4+j=N) (ok : F 1 3=0 ∨ (i+4+j)%2=1) : F (i+4) j=0 := by
        rw [step]; by_cases z : F 1 3=0
        · rw [ih _ (by omega) _ _ rfl (Or.inl z),ih _ (by omega) _ _ rfl (Or.inl z),
            ih _ (by omega) _ _ rfl (Or.inl z),ih _ (by omega) _ _ rfl (Or.inl z)]; ring
        · obtain ⟨aa,cc⟩ := lost z; have p := ok.resolve_left z
          rw [aa,cc,zero_mul,zero_mul,ih _ (by omega) (i+2) j rfl (Or.inr (by omega)),
            ih _ (by omega) i j rfl (Or.inr (by omega))]; ring
      intro i j e ok
      by_cases li : i<4
      · by_cases lj : j<4
        · interval_cases i <;> interval_cases j <;>
            first | exact row _ | exact col _ | exact diag _ | assumption |
              exact ok.resolve_right (by decide) | rw [skew,ok.resolve_right (by decide),neg_zero]
        · obtain ⟨k,rfl⟩ : ∃ k,j=k+4 := ⟨j-4,by omega⟩
          rw [skew,big k i (by omega) (by simpa only [Nat.add_comm (k+4) i] using ok),neg_zero]
      · obtain ⟨k,rfl⟩ : ∃ k,i=k+4 := ⟨i-4,by omega⟩; exact big k j e ok
  exact fun i j => result (i+j) i j rfl

/-- **Adjacent parity degrees detect directed noise memory except for an antipodal mode.**
Consider four known distinct nonzero retentions strictly between minus one and one. At two
times read parity products of prescribed degrees and subtract the reading with time order
reversed. Their directed contrast uses the antisymmetric part of the stationary state-pair
table, whose row sums vanish. More generally the table may be any signed antisymmetric
array with zero row sums. Let $A,B,C,D$ be the four coefficients of the monic polynomial
with these roots, in alternating elementary-symmetric sign order. If the adjacent contrasts
at degrees $(1,2),(2,3),(3,4)$ vanish and $C\ne0$, every directed contrast vanishes.
If $C=0$ but $A\ne0$, the additional $(4,5)$ test suffices. When $A=C=0$, the first two
vanishing tests already force every odd-total-degree contrast to vanish, but can miss an
odd-odd contrast; the regression realizes this with positive stationary transitions. In
all three cases adding $(1,3)$ to the first two tests also suffices. The implications only
require a finite index set with retentions satisfying the common quartic and $D\ne0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 2.49, p. 56, gives the response of a parity at each degree. The
directed consecutive-degree audit for shared recording states is derived here. -/
theorem adjacent_parity_current_audit {I : Type*} [Fintype I] (x : I → ℝ) (J : I → I → ℝ)
    (sk : ∀ i j, J i j = -J j i) (bal : ∀ i, (∑ j, J i j) = 0)
    (a b c d : ℝ) (nd : d ≠ 0)
    (poly : ∀ i, (x i) ^ 4 = a * (x i) ^ 3 - b * (x i) ^ 2 + c * x i - d) :
    let F := fun (n m : ℕ) => ∑ i,∑ j,J i j*(x i)^n*(x j)^m
    F 1 2=0 → F 2 3=0 →
      ((F 1 3=0 ↔ ∀ i j,F i j=0) ∧
        (c≠0 → F 3 4=0 → ∀ i j,F i j=0) ∧
        (c=0 → a≠0 → F 4 5=0 → ∀ i j,F i j=0) ∧
        (a=0 → c=0 → ∀ i j,(i+j)%2=1 → F i j=0)) := by
  classical
  intro F h12 h23
  have skew i j : F i j= -F j i := by
    dsimp only [F]; rw [sum_comm]; simp only [←sum_neg_distrib]; apply sum_congr rfl; intro l _
    apply sum_congr rfl; intro k _; rw [sk k l]; ring
  have col i : F i 0=0 := by
    dsimp only [F]; simp only [pow_zero,mul_one,←sum_mul,bal,zero_mul,sum_const_zero]
  have row i : F 0 i=0 := by rw [skew,col,neg_zero]
  have diag i : F i i=0 := by linarith only [skew i i]
  have recur i j : F (i+4) j=a*F (i+3) j-b*F (i+2) j+c*F (i+1) j-d*F i j := by
    dsimp only [F]; simp only [mul_sum,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl; intro l _; apply sum_congr rfl; intro k _
    simp only [pow_add]; rw [poly]; ring
  have finish (v : F 1 3=0) i j := extendCurrent F a b c d recur skew row h12 h23
    (fun bad => (bad v).elim) i j (Or.inl v)
  have e := recur 0 3; norm_num only [Nat.zero_add,diag,row,h23,neg_mul,zero_mul,mul_zero] at e
  have three : F 3 4= -c*F 1 3 := by linarith only [e,skew 3 4]
  refine ⟨⟨finish,fun z => z 1 3⟩,?_,?_,?_⟩
  · intro nc zero; rw [three,neg_mul,neg_eq_zero,mul_eq_zero] at zero
    exact finish (zero.resolve_left nc)
  · intro zero na fourth; have e4 := recur 0 1; have e5 := recur 1 4
    norm_num only [Nat.zero_add,Nat.reduceAdd,diag,row,zero,mul_zero,zero_mul] at e4 e5
    have t21 : F 2 1=0 := by rw [skew,h12,neg_zero]
    have t34 : F 3 4=0 := by rw [three,zero,neg_zero,zero_mul]
    have e14 : F 1 4=a*F 1 3 := by
      rw [t21] at e4; linear_combination skew 1 4-e4-a*(skew 3 1)
    have prod : a*d*F 1 3=0 := by
      rw [t34,e14] at e5; linear_combination e5+fourth-skew 4 5
    exact finish ((mul_eq_zero.mp prod).resolve_left (mul_ne_zero na nd))
  · intro aa cc i j parity
    exact extendCurrent F a b c d recur skew row h12 h23 (fun _ => ⟨aa,cc⟩) i j (Or.inr parity)

end MathlibExt.Probability
