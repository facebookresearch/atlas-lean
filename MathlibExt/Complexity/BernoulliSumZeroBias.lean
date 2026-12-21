/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset MeasureTheory
open scoped BigOperators Interval

/-- **Replacing a variance-weighted Bernoulli summand by a uniform draw gives zero bias.**
For independent bits of success probabilities $p_i$, center their sum to get $S$ and let
$V=\sum_i p_i(1-p_i)>0$. Independently choose index $i$ with probability $p_i(1-p_i)/V$
and replace its bit by a uniform draw on $[0,1]$, retaining all other bits and the original
centering. The new sum $S^*$ differs from $S$ by at most one and satisfies
$E[Sf(S)]=V E[f'(S^*)]$ for every continuously differentiable real test. Coordinates with
probability zero or one are allowed and are never selected.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.17, p. 136, discusses centering independent summands and
normalizing by total variance. L. Goldstein and G. Reinert, *Stein's method and the zero bias
transformation with application to simple random sampling*, Ann. Appl. Probab. 7(4) (1997),
935–952, read as arXiv:math/0510619v1, Lemma 2.1 (items 2 and 5) and the paragraph after its
proof, give this construction and identity: the zero-bias law of a centered two-valued variable
is uniform between its values, and replacing one summand, chosen with probability proportional
to its variance, by a draw from its zero-bias law gives the zero-bias law of the sum. -/
theorem bernoulli_sum_zero_bias {I : Type*} [Fintype I] [DecidableEq I]
    (p : I → ℝ) (ok : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (non : 0 < ∑ i, p i * (1 - p i)) :
    let W := fun (A T : Finset I) => ∏ i∈A,if i∈T then p i else 1-p i
    let S := fun (T : Finset I) => (T.card:ℝ)-∑ i,p i
    let V := ∑ i,p i*(1-p i); let w := fun i => p i*(1-p i)/V
    let Z := fun (T : Finset I) i (u : ℝ) => S T-(if i∈T then 1 else 0)+u
    (∑ i,w i)=1 ∧ (∀ i,0≤w i) ∧ (∑ T,W univ T)=1 ∧
      (∀ T i u,u∈Set.Icc (0:ℝ) 1 → |Z T i u-S T|≤1) ∧
      ∀ f g : ℝ → ℝ,(∀ x,HasDerivAt f (g x) x) → Continuous g →
        (∑ T,W univ T*S T*f (S T))=
          V*∑ i,w i*∑ T,W univ T*(∫ u in (0:ℝ)..1,g (Z T i u)) := by
  classical
  intro W S V w Z
  have split (i : I) (A : Finset I) (hi : i∉A) (F : Finset I → ℝ) :
      (∑ T∈(insert i A).powerset,W (insert i A) T*F T)=
      ∑ T∈A.powerset,W A T*((1-p i)*F T+p i*F (insert i T)) := by
    rw [sum_powerset_insert hi,←sum_add_distrib]; apply sum_congr rfl; intro T hT
    have sub := mem_powerset.mp hT; have ni : i∉T := fun h => hi (sub h)
    have same : W A (insert i T)=W A T := by
      apply prod_congr rfl; intro j h; simp [mem_insert,ne_of_mem_of_not_mem h hi]
    have raw R : W (insert i A) R=(if i∈R then p i else 1-p i)*W A R := prod_insert hi
    rw [raw,raw,same,ite_eq_right ni,ite_eq_left (mem_insert_self ..)]; ring
  have norm (A : Finset I) : (∑ T∈A.powerset,W A T)=1 := by
    induction A using Finset.induction_on with
    | empty => simp [W]
    | @insert i A hi ih => have h := split i A hi (fun _ => 1); simpa [ih] using h
  refine ⟨?_,fun i => div_nonneg (mul_nonneg (ok i).1 (sub_nonneg.mpr (ok i).2)) non.le,?_,?_,?_⟩
  · dsimp only [w]; rw [←sum_div,div_self non.ne']
  · simpa using norm univ
  · intro T i u hu; dsimp only [Z]
    split <;> apply abs_le.mpr <;> exact ⟨by linarith only [hu.1],by linarith only [hu.2]⟩
  · intro f g der cont; let bit := fun (T : Finset I) (i : I) => if i∈T then (1:ℝ) else 0
    have parts T : S T=∑ i,(bit T i-p i) := by simp [S,bit,sum_sub_distrib,sum_ite_mem]
    have piece i : (∑ T,W univ T*((bit T i-p i)*f (S T)))=
        p i*(1-p i)*∑ T,W univ T*(∫ u in (0:ℝ)..1,g (Z T i u)) := by
      let A := (univ : Finset I).erase i; have hi : i∉A := by simp [A]
      have all : insert i A=univ := insert_erase (mem_univ i)
      have reduce (F : Finset I → ℝ) : (∑ T,W univ T*F T)=
          ∑ T∈A.powerset,W A T*((1-p i)*F T+p i*F (insert i T)) := by
        simpa [all] using split i A hi F
      rw [reduce,reduce,mul_sum]; apply sum_congr rfl; intro T hT
      have ni : i∉T := fun h => hi ((mem_powerset.mp hT) h)
      have st : S (insert i T)=S T+1 := by simp [S,card_insert_of_notMem ni]; ring
      have lo u : Z T i u=S T+u := by simp [Z,ni]
      have up u : Z (insert i T) i u=S T+u := by simp [Z,st]
      have integral : (∫ u in (0:ℝ)..1,g (S T+u))=f (S T+1)-f (S T) := by
        rw [intervalIntegral.integral_comp_add_left]; simp only [add_zero]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => der u)
          (cont.intervalIntegrable _ _)
      simp only [lo,up,integral,st,bit,ite_eq_right ni,mem_insert_self,ite_true]; ring
    have cell T : W univ T*S T*f (S T)=∑ i,W univ T*((bit T i-p i)*f (S T)) := by
      rw [←mul_sum,←sum_mul,←parts]; ring
    simp_rw [cell]; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro i _; rw [piece]
    dsimp only [w]; have nv : V≠0 := non.ne'; field_simp [nv]

end MathlibExt.Probability
