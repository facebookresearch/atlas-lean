/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.InformationMeasures
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open InformationTheory Real

private lemma joint_le_sum {V : Type*} [Fintype V] {n : ℕ} (p : PMF (Fin n → V)) :
    shannonEntropy p ≤ ∑ j, shannonEntropy (p.map (fun x => x j)) := by
  classical
  induction n with
  | zero =>
    have h := shannonEntropy_le_logb_card p; simpa [Fintype.card_fun] using h
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => V)).symm
    have le := shannonEntropy_le_add (p.map e)
    rw [shannonEntropy_map_equiv] at le
    rw [Fin.sum_univ_succ]; apply le.trans; rw [PMF.map_comp,PMF.map_comp]
    change shannonEntropy (p.map (fun x => x 0)) + shannonEntropy (p.map (fun x => Fin.tail x)) ≤ _
    apply add_le_add_right; simpa only [PMF.map_comp,Function.comp_def,Fin.tail] using
      ih (p.map (fun x => Fin.tail x))

/-- **A fresh pointer with bounded entropy loss.** A nonempty family $F$ of tables from
$n>0$ positions to an alphabet of size $q>0$ represents the inputs still possible after a
transcript. Sample a table uniformly from $F$. The entropy loss at a coordinate is the
uniform alphabet entropy $\log_2 q$ minus the marginal entropy there, in bits. Write
$B=n\log_2 q-\log_2|F|$. Suppose at most $n/16$ positions have been visited, and the law
of the next position has total variation distance at most $1/4$ from uniform. Some unvisited
position then has entropy loss at most $4B/n$ and next-position probability at least $1/(2n)$.
This quantifies the choice of a coordinate without assuming that the remaining table entries
are independent.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 6, Claims 6.18–6.19, pp. 90–91.
The conclusion is the coordinate-selection step for uniform unconstrained table inputs,
not the full lower bound on communication rounds. -/
theorem fresh_pointer_entropy_loss {n : ℕ} [NeZero n] {V : Type*} [Fintype V]
    (F : Finset (Fin n → V)) (non : F.Nonempty) (seen : Finset (Fin n)) (hs : 16 * seen.card ≤ n)
    (q : PMF (Fin n)) (tv : (∑ i, |(q i).toReal - 1 / n|) / 2 ≤ 1 / 4) :
    let p := (PMF.uniformFinset F non)
    let loss := fun i => logb 2 (Fintype.card V) - shannonEntropy (p.map (fun x => x i))
    let B := n*logb 2 (Fintype.card V) - logb 2 F.card
    ∃ i ∉ seen, loss i ≤ 4*B/n ∧ 1/(2*n) ≤ (q i).toReal := by
  classical
  intro p loss B
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have pn : Nonempty (↥F) := non.to_subtype
  let μ := PMF.uniformFintype (↥F)
  have map : μ.map Subtype.val = p := by
    ext x; rw [PMF.map_apply,tsum_fintype]; dsimp [p,μ]; simp only [Fintype.card_coe]
    by_cases hx : x ∈ F
    · rw [ite_eq_left hx, sum_eq_single (⟨x,hx⟩ : ↥F)]
      · simp
      · intro y _ ne; have e : x ≠ y.val := fun eq => ne (Subtype.ext eq.symm); simp [e]
      · simp
    · rw [ite_eq_right hx]; apply sum_eq_zero; intro y _
      have e : x ≠ y.val := fun eq => hx (eq ▸ y.property); simp [e]
  have ent : shannonEntropy p = logb 2 F.card := by
    rw [← map,shannonEntropy_map_of_injective _ _ Subtype.val_injective]
    simpa only [Fintype.card_coe] using (shannonEntropy_eq_logb_card_iff μ).mpr rfl
  have nonneg (i) : 0 ≤ loss i := sub_nonneg.mpr (shannonEntropy_le_logb_card _)
  have total : ∑ i, loss i ≤ B := by
    dsimp [loss,B]; rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul, ← ent]
    linarith [joint_le_sum p]
  have B0 := (sum_nonneg fun i _ => nonneg i).trans total
  let H := univ.filter fun i => 4*B/n < loss i
  have high : 4*H.card ≤ n := by
    by_cases zero : B = 0
    · have all (i) : loss i = 0 := le_antisymm
        ((single_le_sum (fun j _ => nonneg j) (mem_univ i)).trans (zero ▸ total)) (nonneg i)
      simp [H,zero,all]
    · have le := sum_le_sum (s := H) (fun i hi => (mem_filter.mp hi).2.le)
      rw [sum_const,nsmul_eq_mul] at le
      have budget := le.trans ((sum_le_univ_sum_of_nonneg nonneg).trans total)
      have bound := (div_le_iff₀ np).mp (by
        simpa only [mul_div_assoc] using budget : (H.card:ℝ)*(4*B)/n ≤ B)
      have pos := lt_of_le_of_ne B0 (Ne.symm zero)
      have hh : B*(4*(H.card:ℝ)) ≤ B*n := by nlinarith only [bound]
      exact_mod_cast le_of_mul_le_mul_left hh pos
  let L := univ.filter fun i => (q i).toReal < 1/(2*n)
  have sq : ∑ i, (q i).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top q i),
      ← tsum_fintype (L := .unconditional (Fin n)),q.tsum_coe,ENNReal.toReal_one]
  have diff : (∑ i : Fin n, (1/(n:ℝ) - (q i).toReal)) = 0 := by rw [sum_sub_distrib,sq]; simp
  have low : 2*L.card ≤ n := by
    let t i := 1/(n:ℝ) - (q i).toReal
    have f i : (if i ∈ L then 1/(n:ℝ) else 0) ≤ |t i|+t i := by
      by_cases h : i ∈ L
      · have hh := (mem_filter.mp h).2
        rw [show (1:ℝ)/(2*n) = (1/n)/2 by ring] at hh
        have non : 0 ≤ t i := by dsimp [t]; linarith [show (0:ℝ) ≤ 1/n by positivity]
        rw [ite_eq_left h,abs_of_nonneg non]; dsimp [t]; linarith
      · rw [ite_eq_right h]; linarith [neg_le_abs (t i)]
    have le := sum_le_sum (s := univ) (fun i _ => f i)
    simp only [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,sum_add_distrib,t,
      abs_sub_comm (1/(n:ℝ)),diff,add_zero] at le
    have hh : (L.card:ℝ) /n ≤ 1/2 := by rw [← mul_one_div]; linarith only [le,tv]
    have := (div_le_iff₀ np).mp hh; exact_mod_cast (by linarith : 2*(L.card:ℝ) ≤ n)
  have card := (card_union_le (seen ∪ H) L).trans (Nat.add_le_add_right (card_union_le seen H) _)
  have ne : seen ∪ H ∪ L ≠ univ := by
    intro eq; rw [eq,card_univ,Fintype.card_fin] at card; have := NeZero.pos n; omega
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => ne (eq_univ_of_forall h))
  simp only [mem_union,not_or,H,L,mem_filter,mem_univ,true_and,not_lt] at hi
  exact ⟨i,hi.1.1,hi.1.2,hi.2⟩

end MathlibExt.Computability.CommunicationComplexity
