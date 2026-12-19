/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Invisible changes of total magnitude in pair sketches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76. Vadhan asks for a frequency second-moment estimate. The restricted
reader here retains the squared signed sum of each named pair but discards the sign.
-/

@[expose] public section
namespace MathlibExt.Probability.UnsignedPairSketchTotalJump
open Finset

/-- **Energy of a signed sketch restricted to two distinct named keys.**
Each key contributes its signed real load. The pair channel squares their
sum, erasing its sign. A separate unrestricted sketch would instead square
the sum over the whole roster. The latter is not among the pair readings.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76. Vadhan motivates sketches for a frequency second moment. This
inverse problem concerns a table of individual two-key energies. -/
def energy {I : Type*} (x : I → ℝ) (i j : I) := (x i+x j)^2

private theorem rigidSide {I : Type*} [Fintype I] (o : I) (u v : I → ℝ)
    (pu : u o ≠ 0) (pv : v o ≠ 0) (sv : (∑ i, v i) ≠ 0)
    (pair : ∀ i j, i ≠ j → u i + u j = 0 ∨ v i + v j = 0)
    (S : Finset I) (many : 2 < S.card) (left : ∀ i ∈ S, u i = -u o) :
    ∀ i,i≠o → v i=0 ∧ u i= -u o := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp many
  have sum0 i j (hi : i∈S) (hj : j∈S) (ne : i≠j) : v i+v j=0 := by
    apply (pair i j ne).resolve_left; rw [left _ hi,left _ hj]; intro eq; apply pu; linarith
  have va : v a=0 := by linarith only [sum0 a b ha hb ab,sum0 a c ha hc ac,sum0 b c hb hc bc]
  have forAll i (ne : i≠o) : (v i=0 ∧ u i= -u o) ∨ (v i= -v o ∧ u i=u o) := by
    by_cases z : v i=0
    · left; refine ⟨z,?_⟩; have h := (pair i o ne).resolve_right (by simpa [z] using pv); linarith
    · right; have ia : i≠a := fun e ↦ z (e ▸ va)
      have e := (pair i a ia).resolve_right (by simpa [va] using z); rw [left _ ha] at e
      have neq : u i+u o≠0 := by intro q; apply pu; linarith only [e,q]
      have h := (pair i o ne).resolve_left neq
      exact ⟨by linarith,by linarith⟩
  intro i hi
  rcases forAll i hi with ok|bad
  · exact ok
  exfalso; apply sv; rw [←sum_erase_add _ _ (mem_univ o)]
  have eq : ∑ j∈univ.erase o,v j=v i := by
    apply sum_eq_single i
    · intro j hj ji; rcases forAll j (mem_erase.mp hj).1 with ok|q
      · exact ok.1
      · rcases pair j i ji with l|l
        · rw [q.2,bad.2] at l; exact (pu (by linarith only [l])).elim
        · rw [q.1,bad.1] at l; exact (pv (by linarith only [l])).elim
    · intro h; exact (h (mem_erase.mpr ⟨hi,mem_univ _⟩)).elim
  rw [eq,bad.1,neg_add_cancel]

/-- **A change in squared total can hide only at one site against a flat background.**
On at least six named labels suppose the squared full totals of two real
signed load vectors differ. Equality of every distinct-pair energy holds
exactly when, after a possible common sign flip of the rival, both vectors
are one nonzero constant off one site and the two loads at that site sum to
minus twice this background. This is not a classification of ties with the
same squared total.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.6, pp. 75–76. Vadhan uses signed combinations in a second-moment sketch. Only the
magnitudes on named pairs are available here; no zero-sum restriction is placed on either load
vector. -/
theorem classify {I : Type*} [Fintype I] (many : 6 ≤ Fintype.card I)
    (x y : I → ℝ) (change : (∑ i, x i) ^ 2 ≠ (∑ i, y i) ^ 2) :
    (∀ i j,i≠j → energy x i j=energy y i j) ↔
    ∃ o : I,∃ c e : ℝ,c≠0 ∧ (e=1 ∨ e= -1) ∧ x o+e*y o= -2*c ∧
      ∀ i,i≠o → x i=c ∧ e*y i=c := by
  classical
  let u := fun i ↦ x i-y i; let v := fun i ↦ x i+y i
  have su : (∑ i,u i)≠0 := by
    dsimp [u]
    rw [sum_sub_distrib]
    intro eq
    exact change (by rw [sub_eq_zero.mp eq])
  have sv : (∑ i,v i)≠0 := by
    dsimp [v]
    rw [sum_add_distrib]
    intro eq
    apply change
    nlinarith only [congrArg (·*((∑ i,x i)-(∑ i,y i))) eq]
  constructor
  · intro obs; have pair i j (ne : i≠j) : u i+u j=0 ∨ v i+v j=0 := by
      have h := obs i j ne; dsimp only [energy] at h
      apply mul_eq_zero.mp; dsimp [u,v]; linear_combination h
    obtain ⟨i,_,ui⟩ := exists_ne_zero_of_sum_ne_zero su
    obtain ⟨j,_,vj⟩ := exists_ne_zero_of_sum_ne_zero sv
    have common : ∃ o,u o≠0 ∧ v o≠0 := by
      by_cases z : v i=0
      · refine ⟨j,?_,vj⟩; intro uj; have ij : i≠j := fun h ↦ vj (h ▸ z)
        simpa [z,uj,ui,vj] using pair i j ij
      · exact ⟨i,ui,z⟩
    obtain ⟨o,uo,vo⟩ := common; let D := univ.erase o
    let S := D.filter (fun i ↦ u i= -u o); let T := D.filter (fun i ↦ ¬u i= -u o)
    have count : S.card+T.card=D.card := card_filter_add_card_filter_not (s:=D) _
    have dc : D.card+1=Fintype.card I := card_erase_add_one (mem_univ o)
    by_cases big : 2<S.card
    · have fit := rigidSide o u v uo vo sv pair S big (fun i hi ↦ (mem_filter.mp hi).2)
      have nz := div_ne_zero (neg_ne_zero.mpr uo) (by norm_num : (2:ℝ)≠0)
      refine ⟨o,-u o/2,-1,nz,Or.inr rfl,by dsimp [u]; ring,?_⟩
      intro i hi
      obtain ⟨a,b⟩ := fit i hi
      dsimp only [v,u] at a b ⊢
      constructor <;> linarith only [a,b]
    · have fit := rigidSide o v u vo uo su (fun i j ne ↦ (pair i j ne).symm) T (by omega) (by
        intro i hi
        obtain ⟨h,z⟩ := mem_filter.mp hi
        have neq : u i+u o≠0 := by intro eq; apply z; linarith only [eq]
        have e := (pair i o (mem_erase.mp h).1).resolve_left neq; linarith only [e])
      have nz := div_ne_zero (neg_ne_zero.mpr vo) (by norm_num : (2:ℝ)≠0)
      refine ⟨o,-v o/2,1,nz,Or.inl rfl,by dsimp [v]; ring,?_⟩
      intro i hi
      obtain ⟨a,b⟩ := fit i hi
      dsimp only [v,u] at a b ⊢
      constructor <;> linarith only [a,b]
  · rintro ⟨o,c,e,_,sign,ex,h⟩ i j ne; dsimp [energy]; rcases sign with rfl|rfl <;>
      by_cases io : i=o <;> by_cases jo : j=o <;> subst_vars <;> try contradiction
    all_goals first
      | have l := h _ io; have r := h _ jo; grind
      | have l := h _ io; grind
      | have r := h _ jo; grind

end MathlibExt.Probability.UnsignedPairSketchTotalJump
