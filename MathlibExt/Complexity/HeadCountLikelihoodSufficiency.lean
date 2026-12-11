/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A head count preserves product-law likelihood ratios precisely for a common odds change.**
For two products of independent bits let $a_i,b_i>0$ be the respective odds of a head. On
head set $S$ the likelihood ratio depends only on its size if and only if every $b_i/a_i$
is the same. This is equivalent to the conditional laws within every count layer agreeing.
It already suffices to check the singleton likelihood ratios. Under a common factor $r$ the
ratio at count $k$ is $r^k$ times the ratio of the two empty-set probabilities.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, considers stratification of coin strings by
their number of ones. The exact criterion for a count to retain likelihood ratios between two
heterogeneous positive product laws and the explicit within-count reweighting relation are
proved here. -/
theorem head_count_likelihood_sufficiency {n : ℕ} (a b : Fin n → ℝ)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    let Z := fun w : Fin n → ℝ => ∏ i,(1+w i)
    let P := fun (w : Fin n → ℝ) (S : Finset (Fin n)) => (∏ i∈S,w i)/Z w
    let L := fun w (S : Finset (Fin n)) => ∑ T : Finset (Fin n) with T.card=S.card,P w T
    let R := fun S => P b S/P a S
    let counts := ∀ S T : Finset (Fin n), S.card=T.card → R S=R T
    let odds := ∃ r : ℝ,0<r ∧ ∀ i,b i=r*a i
    ((∑ S,P a S)=1 ∧ (∑ S,P b S)=1) ∧ (counts ↔ odds) ∧
      (odds ↔ ∀ i j : Fin n,R {i}=R {j}) ∧
      (counts ↔ ∀ S,P a S/L a S=P b S/L b S) ∧
      ∀ r : ℝ,(∀ i,b i=r*a i) → ∀ S,R S=R ∅*r^S.card := by
  classical
  intro Z P L R counts odds
  have zpos w (pos : ∀ i,0<w i) : 0<Z w := prod_pos fun i _ => by linarith only [pos i]
  have positive w (pos : ∀ i,0<w i) S : 0<P w S := div_pos (prod_pos fun i _ => pos i) (zpos w pos)
  have layer w (pos : ∀ i,0<w i) S : 0<L w S := sum_pos' (fun T _ => (positive w pos T).le)
    ⟨S,by simp,positive w pos S⟩
  have norm w (pos : ∀ i,0<w i) : (∑ S,P w S)=1 := by
    dsimp only [P]; rw [←sum_div]; have total : (∑ S : Finset (Fin n),∏ i∈S,w i)=Z w := by
      dsimp only [Z]; rw [prod_one_add,powerset_univ]
    rw [total,div_self (zpos _ pos).ne']
  have scaled r (e : ∀ i,b i=r*a i) S : R S=R ∅*r^S.card := by
    dsimp only [R,P]; simp_rw [e,prod_mul_distrib,prod_const,prod_empty,card_empty,pow_zero]
    field_simp [(zpos a ha).ne',(zpos b hb).ne', (prod_pos (s := S) fun i _ => ha i).ne']
  have sc : odds → counts := by rintro ⟨r,_,e⟩ S T eq; rw [scaled r e S,scaled r e T,eq]
  have ss : counts → ∀ i j : Fin n,R {i}=R {j} := fun h i j => h _ _ (by simp)
  have so : (∀ i j : Fin n,R {i}=R {j}) → odds := by
    intro same; cases isEmpty_or_nonempty (Fin n) with
    | inl h => exact ⟨1,one_pos,fun i => isEmptyElim i⟩
    | inr h =>
      let j := Classical.choice h; refine ⟨b j/a j,div_pos (hb j) (ha j),?_⟩; intro i
      have e := same i j; dsimp only [R,P] at e; simp only [prod_singleton] at e
      field_simp [(ha i).ne',(ha j).ne',(zpos a ha).ne',(zpos b hb).ne'] at e ⊢
      nlinarith only [e,(zpos a ha),(zpos b hb)]
  refine ⟨⟨norm a ha,norm b hb⟩,⟨fun h => so (ss h),sc⟩,⟨fun h => ss (sc h),so⟩,⟨?_,?_⟩,scaled⟩
  · intro ok S; have mass : L b S=R S*L a S := by
      dsimp only [L]; rw [mul_sum]; apply sum_congr rfl; intro T inT
      rw [←ok T S (mem_filter.mp inT).2]; exact (div_mul_cancel₀ _ (positive a ha T).ne').symm
    rw [mass]; dsimp only [R]
    field_simp [(positive a ha S).ne',(positive b hb S).ne',(layer a ha S).ne']
  · intro ok S T eq; have la : L a S=L a T := by simp [L,eq]
    have lb : L b S=L b T := by simp [L,eq]
    have eqratio U : R U=L b U/L a U := by
      have h := (div_eq_div_iff (layer a ha U).ne' (layer b hb U).ne').mp (ok U)
      apply (div_eq_div_iff (positive a ha U).ne' (layer a ha U).ne').mpr; linarith only [h]
    rw [eqratio,eqratio,la,lb]

end MathlibExt.Probability
