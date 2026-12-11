/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeNoiseStability
public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

private lemma chord (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (j k : ℕ) :
    let L := fun d : ℕ => r ^ j + ((d : ℝ) - j) * (r ^ (j+1) - r ^ j)
    L k ≤ r ^ k ∧ (L k = r ^ k ↔ k = j ∨ k = j+1) := by
  intro L
  have step (i : ℕ) : L (i+1) - L i = r^j*(r-1) := by dsimp [L]; push_cast; ring
  have diff (i : ℕ) : r^(i+1)-r^i = r^i*(r-1) := by rw [pow_succ]; ring
  have hj : L j = r^j := by simp [L]
  have hs : L (j+1) = r^(j+1) := by dsimp [L]; push_cast; ring
  have left (d : ℕ) : d ≤ j → L d ≤ r^d ∧ (d < j → L d < r^d) := by
    intro dj; induction dj using Nat.decreasingInduction with
    | self => exact ⟨hj.le,fun h => (lt_irrefl _ h).elim⟩
    | of_succ i hi ih =>
      have gap := mul_lt_mul_of_neg_right (pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 hi)
        (sub_neg.mpr hr.2)
      have strict : L i < r^i := by linarith only [gap,step i,diff i,ih.1]
      exact ⟨strict.le,fun _ => strict⟩
  have right (d : ℕ) (hd : j+1 ≤ d) : L d ≤ r^d ∧ (j+1 < d → L d < r^d) := by
    induction d, hd using Nat.le_induction with
    | base => exact ⟨hs.le,fun h => (lt_irrefl _ h).elim⟩
    | succ i hi ih =>
      have ji : j < i := by omega
      have gap := mul_lt_mul_of_neg_right (pow_lt_pow_right_of_lt_one₀ hr.1 hr.2 ji)
        (sub_neg.mpr hr.2)
      have strict : L (i+1) < r^(i+1) := by linarith only [gap,step i,diff i,ih.1]
      exact ⟨strict.le,fun _ => strict⟩
  rcases lt_trichotomy k j with h|rfl|h
  · exact ⟨(left k h.le).1,iff_of_false ((left k h.le).2 h).ne (by omega)⟩
  · exact ⟨hj.le,iff_of_true hj (Or.inl rfl)⟩
  · rcases eq_or_lt_of_le (show j+1≤k by omega) with e|e
    · subst k; exact ⟨hs.le,iff_of_true hs (Or.inr rfl)⟩
    · exact ⟨(right k e.le).1,iff_of_false ((right k e.le).2 e).ne (by omega)⟩

/-- **Two consecutive Fourier degrees determine a lower envelope for centered noise stability.**
For a real score on the uniform Boolean cube write $V$ for variance and $I$ for total
influence. At correlation $0<r<1$, subtract the squared mean from stability. The result
is at least $V r^j+(I-jV)(r^{j+1}-r^j)$ for every natural $j$, in particular for the
integer part of $I/V$ when $V>0$. Equality for a specified $j$ means that every nonempty
Walsh coefficient outside degrees $j,j+1$ vanishes. Constant scores are allowed.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 9.29, p. 276, whose hint asks for a variance-normalized
exponential stability lower bound at correlation one third. The stronger adjacent-integer bound
at every interior positive correlation, its exact remainder criterion and equality cases are
proved here. The full general-variance KKL theorem is not claimed. -/
theorem adjacent_degree_stability_envelope {n : ℕ} (f : BoolCube n → ℝ) (r : ℝ)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (j : ℕ) :
    let V := boolVariance f
    let I := boolTotalInfluence f
    let B := V*r^j + (I-j*V)*(r^(j+1)-r^j)
    let C := boolNoiseStab r f - (boolFourierCoeff n f ∅)^2
    B ≤ C ∧ (B=C ↔ ∀ S : Finset (Fin n), S.Nonempty → S.card≠j → S.card≠j+1 →
      boolFourierCoeff n f S=0) := by
  classical
  intro V I B C
  let A := univ.filter (Finset.Nonempty : Finset (Fin n) → Prop)
  let w S := (boolFourierCoeff n f S)^2
  let L (k : ℕ) := r^j+((k:ℝ)-j)*(r^(j+1)-r^j)
  have rem (S : Finset (Fin n)) := (chord r hr j S.card).1
  have sumSplit (h : Finset (Fin n) → ℝ) : (∑ S,h S)=(∑ S∈A,h S)+h ∅ := by
    dsimp [A]; rw [← sum_filter_add_sum_filter_not univ Finset.Nonempty h]; simp [sum_filter]
  have v : V=∑ S∈A,w S := boolVariance_eq_sum_sq f
  have i : I=∑ S∈A,(S.card:ℝ)*w S := by
    dsimp only [I]; rw [boolTotalInfluence_eq_sum_card_mul_sq,sumSplit]; simp [w]
  have stab : C=∑ S∈A,r^S.card*w S := by
    dsimp only [C]; rw [boolNoiseStab_eq_sum,sumSplit]; simp [w]
  have b : B=∑ S∈A,L S.card*w S := by
    let m := r^(j+1)-r^j
    have term S : L S.card*w S=(r^j-j*m)*w S+m*((S.card:ℝ)*w S) := by dsimp [L,m]; ring
    simp_rw [term,sum_add_distrib,← mul_sum,← v,← i]; dsimp only [B,m]; ring
  have gap : C-B=∑ S∈A,(r^S.card-L S.card)*w S := by
    rw [stab,b,← sum_sub_distrib]; congr 1; ext S; ring
  have nn S (_ : S∈A) := mul_nonneg (sub_nonneg.mpr (rem S)) (sq_nonneg (boolFourierCoeff n f S))
  refine ⟨by linarith only [gap,sum_nonneg nn],?_⟩
  rw [eq_comm (a := B),← sub_eq_zero,gap,sum_eq_zero_iff_of_nonneg nn]
  constructor
  · intro eq S hs hj hk
    have z := eq S (show S∈A from mem_filter.mpr ⟨mem_univ _,hs⟩)
    have ne : r^S.card-L S.card≠0 := by
      intro e; exact ((chord r hr j S.card).2.mp (sub_eq_zero.mp e).symm).elim hj hk
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp z).resolve_left ne)
  · intro h S hs
    change (r^S.card-L S.card)*w S=0
    by_cases a : S.card=j ∨ S.card=j+1
    · rw [show L S.card = r^S.card from (chord r hr j S.card).2.mpr a]; simp
    · simp [w,h S (mem_filter.mp hs).2 (fun e => a (.inl e)) (fun e => a (.inr e))]

end BooleanCube
