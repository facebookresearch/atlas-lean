/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Full-agreement range for three uniform ternary reports.**
Three reports each take three equally probable labels, with unrestricted dependence.
Write $a,b,c$ for agreement of reports $12,23,13$. Exactly the values in
$[\max(0,(a+b+c-1)/2),\min(a,b,c)]$ can be their probability of all agreeing.
An empty interval thus detects an incompatible set of pair readings. In particular,
uniform one-report histograms do not tighten these five-pattern bounds.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.33(b), pp. 240–241, asks about equality probabilities for
alphabet-valued outputs under noise. The complete feasible interval of three-way agreement given
three pairwise agreements and uniform ternary margins is proved here. -/
theorem three_report_agreement_interval (a b c t : ℝ) :
    let sum3 := fun (M : Fin 3 → Fin 3 → Fin 3 → ℝ) => ∑ i,∑ j,∑ k,M i j k
    let fit := fun (M : Fin 3 → Fin 3 → Fin 3 → ℝ) =>
      (∀ i j k,0≤M i j k) ∧ (∀ i,(∑ j,∑ k,M i j k)=1/3) ∧
      (∀ j,(∑ i,∑ k,M i j k)=1/3) ∧ (∀ k,(∑ i,∑ j,M i j k)=1/3) ∧
      sum3 (fun i j k => if i=j then M i j k else 0)=a ∧
      sum3 (fun i j k => if j=k then M i j k else 0)=b ∧
      sum3 (fun i j k => if i=k then M i j k else 0)=c ∧ (∑ i,M i i i)=t
    (∃ M,fit M) ↔ t∈Set.Icc (max 0 ((a+b+c-1)/2)) (min a (min b c)) := by
  classical
  intro sum3 fit
  constructor
  · rintro ⟨M,nn,marg,_,_,ea,eb,ec,et⟩
    have mass : sum3 M=1 := by dsimp only [sum3]; simp_rw [marg]; norm_num
    let E := fun (F : Fin 3 → Fin 3 → Fin 3 → ℝ) => sum3 F
    have non (F : Fin 3 → Fin 3 → Fin 3 → ℝ) (h : ∀ i j k,0≤F i j k) : 0≤E F :=
      sum_nonneg (fun i _ => sum_nonneg (fun j _ => sum_nonneg (fun k _ => h i j k)))
    let A := fun i j k => if i=j then M i j k else 0
    let B := fun i j k => if j=k then M i j k else 0
    let C := fun i j k => if i=k then M i j k else 0
    let D := fun i j k => if i=j ∧ j=k then M i j k else 0
    have full : E D=t := by dsimp only [E,D,sum3]; simpa [ite_and] using et
    have sub (F G : Fin 3 → Fin 3 → Fin 3 → ℝ) : E (fun i j k => F i j k-G i j k)=E F-E G := by
      dsimp only [E,sum3]; simp_rw [sum_sub_distrib]
    have combine : E (fun i j k => M i j k-A i j k-B i j k-C i j k+D i j k+D i j k)=
        E M-E A-E B-E C+E D+E D := by dsimp only [E,sum3]; simp_rw [sum_add_distrib,sum_sub_distrib]
    have slack := non _ (show ∀ i j k,0≤M i j k-A i j k-B i j k-C i j k+D i j k+D i j k from by
      intro i j k; dsimp only [A,B,C,D]; split_ifs <;> grind [nn i j k])
    change E M=1 at mass; change E A=a at ea; change E B=b at eb; change E C=c at ec
    rw [combine,mass,ea,eb,ec,full] at slack
    have bd (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (h : ∀ i j k,D i j k≤G i j k) : t≤E G := by
      have z := non _ (fun i j k => sub_nonneg.mpr (h i j k)); rw [sub,full] at z; linarith only [z]
    have da : t≤E A := bd A (fun i j k => by dsimp [D,A]; split_ifs <;> grind [nn i j k])
    have db : t≤E B := bd B (fun i j k => by dsimp [D,B]; split_ifs <;> grind [nn i j k])
    have dc : t≤E C := bd C (fun i j k => by dsimp [D,C]; split_ifs <;> grind [nn i j k])
    exact ⟨max_le (et ▸ sum_nonneg (fun i _ => nn i i i)) (by linarith only [slack]),
      le_min (ea ▸ da) (le_min (eb ▸ db) (ec ▸ dc))⟩
  · rintro ⟨lo,hi⟩; rw [max_le_iff] at lo; rw [le_min_iff,le_min_iff] at hi
    let M := fun i j k : Fin 3 => if i=j then (if j=k then t/3 else (a-t)/6)
      else if j=k then (b-t)/6 else if i=k then (c-t)/6 else (1-a-b-c+2*t)/6
    refine ⟨M,fun i j k => ?_,?_,?_,?_,?_,?_,?_,?_⟩
    · dsimp only [M]; split_ifs <;> linarith only [lo.1,lo.2,hi.1,hi.2.1,hi.2.2]
    · intro i; fin_cases i <;> norm_num [M,Fin.sum_univ_succ] <;> ring
    · intro i; fin_cases i <;> norm_num [M,Fin.sum_univ_succ] <;> ring
    · intro i; fin_cases i <;> norm_num [M,Fin.sum_univ_succ] <;> ring
    all_goals norm_num [M,sum3,Fin.sum_univ_succ]; ring

end MathlibExt.Probability
