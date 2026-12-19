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
namespace MathlibExt.Probability
open Finset Filter Set
open scoped BigOperators Topology

/-- **Population prior recalibration contracts by the overlap of the two class laws.**
Let two distinct positive class-conditional tables be fixed and let the true class prior
be interior. A trial prior $t$ is updated to the mean posterior probability of class one
under the true mixture. Its signed error is multiplied by $\sum_i a_i b_i/m_t(i)$,
where $m_t$ is the mixture at the trial prior. The factor lies strictly between zero and
one in the interior. From any interior start all updates remain between the start and
the truth; a single contraction factor below one bounds all subsequent errors.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, introduces finite product laws with positive
atom masses. The population recalibration recursion, exact error factor and geometric rate are
proved here. -/
theorem binary_prior_recalibration {I : Type*} [Fintype I] (a b : I → ℝ)
    (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) (na : (∑ i, a i) = 1) (nb : (∑ i, b i) = 1)
    (diff : a ≠ b) (u t₀ : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) (ht : t₀ ∈ Ioo (0 : ℝ) 1) :
    let m := fun t i => t*a i+(1-t)*b i
    let step := fun t => ∑ i,m u i*(t*a i/m t i)
    let factor := fun t => ∑ i,a i*b i/m t i
    (∀ t∈Ioo (0:ℝ) 1, step t-u=factor t*(t-u) ∧ factor t∈Ioo (0:ℝ) 1) ∧
      ∃ q∈Ioo (0:ℝ) 1,(∀ n,(step^[n] t₀)∈uIcc t₀ u ∧ |step^[n] t₀-u|≤q^n*|t₀-u|) ∧
        Tendsto (fun n => step^[n] t₀) atTop (𝓝 u) := by
  classical
  intro m step factor
  obtain ⟨j,ne⟩ := Function.ne_iff.mp diff; let _ : Nonempty I := ⟨j⟩
  have pos t (h : t∈Ioo (0:ℝ) 1) i : 0<m t i := add_pos (mul_pos h.1 (pa i)) (mul_pos (sub_pos.mpr
    h.2) (pb i))
  have ident t (h : t∈Ioo (0:ℝ) 1) : step t-u=factor t*(t-u) := by
    have cell i : m u i*(t*a i/m t i)-u*a i=(a i*b i/m t i)*(t-u) := by
      field_simp [(pos t h i).ne']; dsimp only [m]; ring
    have sum := sum_congr (s₁ := (Finset.univ : Finset I)) rfl (fun i _ => cell i)
    simpa only [sum_sub_distrib,←mul_sum,←sum_mul,na,mul_one] using sum
  have bound t (h : t∈Ioo (0:ℝ) 1) : factor t∈Ioo (0:ℝ) 1 := by
    have cell i : (1-t)*a i+t*b i-a i*b i/m t i=t*(1-t)*((a i-b i)^2/m t i) := by
      field_simp [(pos t h i).ne']; dsimp only [m]; ring
    have sum := sum_congr (s₁ := (Finset.univ : Finset I)) rfl (fun i _ => cell i)
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,na,nb,mul_one,sub_add_cancel] at sum
    have var := sum_pos' (s := univ) (fun i _ => div_nonneg (sq_nonneg (a i-b i)) (pos t h i).le)
      ⟨j,mem_univ j,div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne)) (pos t h j)⟩
    exact ⟨sum_pos (fun i _ => div_pos (mul_pos (pa i) (pb i)) (pos t h i)) univ_nonempty,
      by dsimp only [factor]; linarith only [sum,mul_pos (mul_pos h.1 (sub_pos.mpr h.2)) var]⟩
  refine ⟨fun t h => ⟨ident t h,bound t h⟩,?_⟩
  have sub : uIcc t₀ u ⊆ Ioo (0:ℝ) 1 := ordConnected_Ioo.uIcc_subset ht hu
  have cf : ContinuousOn factor (uIcc t₀ u) := by
    apply continuousOn_finsetSum; intro i _
    apply continuousOn_const.div (by dsimp only [m]; fun_prop) (fun x hx => (pos x (sub hx) i).ne')
  obtain ⟨v,hv,top⟩ := isCompact_uIcc.exists_isMaxOn nonempty_uIcc cf
  have keep t (h : t∈uIcc t₀ u) : step t∈uIcc t₀ u := by
    have id := ident _ (sub h); have q := bound _ (sub h)
    have move : step t∈uIcc t u := by
      rcases le_total t u with le|le
      · rw [uIcc_of_le le]
        exact ⟨by nlinarith only [id,mul_nonneg (sub_nonneg.mpr q.2.le) (sub_nonneg.mpr le)],
          by nlinarith only [id,mul_nonpos_of_nonneg_of_nonpos q.1.le (sub_nonpos.mpr le)]⟩
      · rw [uIcc_of_ge le]
        have a := mul_nonneg (sub_nonneg.mpr q.2.le) (sub_nonneg.mpr le)
        exact ⟨by nlinarith only [id,mul_nonneg q.1.le (sub_nonneg.mpr le)],by linarith only [id,a]⟩
    exact (ordConnected_uIcc.uIcc_subset h right_mem_uIcc) move
  have all n : (step^[n] t₀)∈uIcc t₀ u ∧ |step^[n] t₀-u|≤factor v^n*|t₀-u| := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ident _ (sub ih.1),abs_mul,
        abs_of_pos (bound _ (sub ih.1)).1,pow_succ',mul_assoc]; exact ⟨keep _ ih.1,
        mul_le_mul (top ih.1) ih.2 (abs_nonneg _) (bound _ (sub hv)).1.le⟩
  refine ⟨factor v,bound _ (sub hv),all,?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (bound _ (sub hv)).1.le (bound _ (sub hv)).2
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => (all n).2)
  simpa using lim.mul_const |t₀-u|

end MathlibExt.Probability
