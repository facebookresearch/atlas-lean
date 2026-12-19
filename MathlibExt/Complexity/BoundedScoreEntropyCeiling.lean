/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Probability
open Finset Real

/-- **A bounded score has entropy at most its ceiling divided by Euler's number.**
For a nonnegative finite score $X\le B$ of positive mean $m$, the natural-log entropy
is at most $m\log(B/m)\le B/e$. The gap in the first comparison is the mean of
$X(\log B-\log X)$, using zero contribution at $X=0$. The overall bound is attained
precisely for endpoint-valued scores on the positive-mass atoms with $m=B/e$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 10.49, p. 320, gives the entropy functional of a nonnegative
score. For natural logarithms, the sharp range bound with a prescribed mean, its exact deficit,
and the maximum B/e over all means on [0,B] are proved here. -/
theorem bounded_score_entropy_ceiling {I : Type*} [Fintype I] (p x : I → ℝ) (B : ℝ)
    (hp : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (hb : 0 < B)
    (range : ∀ i, x i ∈ Set.Icc (0 : ℝ) B) (hm : 0 < ∑ i, p i * x i) :
    let m := ∑ i,p i*x i
    let E := (∑ i,p i*(x i*log (x i)))-m*log m
    m*log (B/m)-E = ∑ i,p i*(x i*(log B-log (x i))) ∧
      E ≤ m*log (B/m) ∧ m*log (B/m) ≤ B/exp 1 ∧
      (E = B/exp 1 ↔ m=B/exp 1 ∧ ∀ i, 0 < p i → x i=0 ∨ x i=B) ∧
      (m ≤ B ∧ (B/exp 1)*log (B/(B/exp 1))=B/exp 1) := by
  classical
  intro m E
  have bound : m ≤ B := by
    calc m ≤ ∑ i,p i*B := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (range i).2 (hp i)
         _ = B := by rw [←sum_mul,mass,one_mul]
  let G i := p i*(x i*(log B-log (x i)))
  have nn i : 0 ≤ G i := by
    rcases eq_or_lt_of_le (range i).1 with h|h
    · simp [G,←h]
    · exact mul_nonneg (hp i) (mul_nonneg h.le (sub_nonneg.mpr (log_le_log h (range i).2)))
  have gap : m*log (B/m)-E = ∑ i,G i := by
    have ex i : G i=(p i*x i)*log B-p i*(x i*log (x i)) := by dsimp [G]; ring
    simp_rw [ex,sum_sub_distrib,←sum_mul]; rw [log_div hb.ne' hm.ne']; dsimp [E,m]; ring
  have le1 : E ≤ m*log (B/m) := by linarith [sum_nonneg (s := univ) (fun i _ => nn i)]
  let t := B/exp 1/m
  have tp : 0 < t := div_pos (div_pos hb (exp_pos _)) hm
  have form : log (B/m)=1+log t := by
    dsimp [t]
    rw [log_div (div_ne_zero hb.ne' (exp_ne_zero _)) hm.ne',log_div hb.ne' (exp_ne_zero _),
      log_exp,log_div hb.ne' hm.ne']; ring
  have scale : m*t=B/exp 1 := by dsimp [t]; field_simp [show m ≠ 0 from hm.ne']
  have le2 : m*log (B/m) ≤ B/exp 1 := by
    rw [form,←scale]; apply mul_le_mul_of_nonneg_left _ hm.le; linarith [log_le_sub_one_of_pos tp]
  have loc : m*log (B/m)=B/exp 1 ↔ m=B/exp 1 := by
    constructor
    · intro eq; by_contra ne
      have nt : t ≠ 1 := fun e => ne (by simpa [e] using scale)
      have strict := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos tp nt) hm
      rw [form,←scale] at eq; linarith only [eq,strict]
    · intro eq; have h : t=1 := by dsimp [t]; rw [←eq,div_self hm.ne']
      rw [form,h,log_one,add_zero,mul_one,eq]
  have atom : (∑ i,G i)=0 ↔ ∀ i, 0 < p i → x i=0 ∨ x i=B := by
    rw [sum_eq_zero_iff_of_nonneg fun i _ => nn i]; constructor
    · intro van i pi; by_cases z : x i=0
      · exact Or.inl z
      · have eq := (mul_eq_zero.mp (van i (mem_univ _))).resolve_left pi.ne'
        have lg := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left z)
        exact Or.inr ((log_injOn_pos hb (lt_of_le_of_ne (range i).1 (Ne.symm z)) lg).symm)
    · intro h i _; by_cases z : p i=0
      · simp [G,z]
      · rcases h i (lt_of_le_of_ne (hp i) (Ne.symm z)) with a|a <;> simp [G,a]
  refine ⟨gap,le1,le2,⟨?_,?_⟩,?_⟩
  · intro h; exact ⟨loc.mp (le_antisymm le2 (h ▸ le1)),atom.mp (by linarith)⟩
  · rintro ⟨h,aa⟩; have e := atom.mpr aa; have l := loc.mpr h; linarith only [gap,e,l]
  · refine ⟨bound,?_⟩
    have e : B/(B/exp 1)=exp 1 := by field_simp
    rw [e,log_exp,mul_one]

end MathlibExt.Probability
