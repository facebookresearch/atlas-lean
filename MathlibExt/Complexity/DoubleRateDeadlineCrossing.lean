/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **Two batch-completion curves cross once when the larger batch runs at twice the rate.**
Let $0<n<m$. All tasks must finish by the deadline. With single-clock baseline survival
$q$, the independent batches complete with probabilities $(1-q)^n$ and $(1-q^2)^m$.
Their ratio peaks at $q=n/(2m-n)$. It equals one at precisely one interior survival
level, strictly beyond that peak. Thus the larger batch wins at long deadlines but
loses at short ones, despite its faster individual clocks.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 2.7, p. 45, groups bits into conjunctions for the tribes
function. The crossing between completion probabilities for independent deadline indicators is
proved here. -/
theorem double_rate_deadline_crossing (n k : ℕ) (pn : 0 < n) (pk : 0 < k) :
    let m := n+k; let z := (n:ℝ)/(n+2*k); let R := fun q : ℝ => (1-q)^k*(1+q)^m
    z∈Ioo (0:ℝ) 1 ∧ StrictMonoOn R (Icc 0 z) ∧ StrictAntiOn R (Icc z 1) ∧
      ∃! t,t∈Ioo z 1 ∧ ∀ q∈Ioo (0:ℝ) 1,
        ((1-q^2)^m=(1-q)^n ↔ q=t) ∧ ((1-q)^n<(1-q^2)^m ↔ q<t) := by
  intro m z R
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pk.ne'; have rn : 0<(n:ℝ) := by exact_mod_cast pn
  have den : 0<(n:ℝ)+2*(a+1) := by positivity
  have hz : z∈Ioo (0:ℝ) 1 := by
    dsimp only [z]; push_cast
    exact ⟨div_pos rn den,(div_lt_one den).mpr (by linarith only [(Nat.cast_nonneg a : 0≤(a:ℝ))])⟩
  have bal : z*((n:ℝ)+2*(a+1))=n := by dsimp only [z]; push_cast; field_simp
  let f := fun q : ℝ => (1-q)^a*(1+q)^(n+a)*((n:ℝ)-((n:ℝ)+2*(a+1))*q)
  have deriv q : HasDerivAt R (f q) q := by
    have u := ((hasDerivAt_const q (1:ℝ)).sub (hasDerivAt_id q)).pow (a+1)
    have v := ((hasDerivAt_const q (1:ℝ)).add (hasDerivAt_id q)).pow (n+a+1)
    convert u.mul v using 1
    · funext x; rfl
    · dsimp [f]; rw [pow_succ (1-q) a,pow_succ (1+q) (n+a)]; push_cast; ring
  have cont : Continuous R := continuous_iff_continuousAt.mpr fun q => (deriv q).continuousAt
  have up : StrictMonoOn R (Icc 0 z) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) cont.continuousOn
    intro q h; rw [interior_Icc] at h; rw [(deriv q).deriv]
    have lt := mul_lt_mul_of_pos_right h.2 den; dsimp only [f]; apply mul_pos
    · exact mul_pos (pow_pos (sub_pos.mpr (h.2.trans hz.2)) _) (pow_pos (by linarith only [h.1]) _)
    · linarith only [lt,bal]
  have down : StrictAntiOn R (Icc z 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..) cont.continuousOn
    intro q h; rw [interior_Icc] at h; rw [(deriv q).deriv]
    have lt := mul_lt_mul_of_pos_right h.1 den; dsimp only [f]; apply mul_neg_of_pos_of_neg
    · exact mul_pos (pow_pos (sub_pos.mpr h.2) _) (pow_pos (by linarith only [hz.1,h.1]) _)
    · linarith only [lt,bal]
  have r0 : R 0=1 := by simp [R]
  have r1 : R 1=0 := by simp [R]
  have max : 1<R z := r0 ▸ up ⟨le_rfl,hz.1.le⟩ ⟨hz.1.le,le_rfl⟩ hz.1
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc' hz.2.le cont.continuousOn
    (show 1∈Icc (R 1) (R z) by rw [r1]; exact ⟨zero_le_one,max.le⟩)
  have zl : z<t := lt_of_le_of_ne ht.1 (by rintro rfl; linarith only [eq,max])
  have tr : t<1 := lt_of_le_of_ne ht.2 (by rintro rfl; linarith only [eq,r1])
  have ratio q : (1-q^2)^m=(1-q)^n*R q := by
    dsimp only [R,m]; rw [show 1-q^2=(1-q)*(1+q) by ring,mul_pow,pow_add (1-q)]; ring
  have test q (h : q∈Ioo (0:ℝ) 1) : ((1-q^2)^m=(1-q)^n ↔ q=t) ∧ ((1-q)^n<(1-q^2)^m ↔ q<t) := by
    have p := pow_pos (sub_pos.mpr h.2) n; rw [ratio]
    suffices cmp : (R q=1 ↔ q=t) ∧ (1<R q ↔ q<t) by
      have a : (1-q)^n*R q=(1-q)^n ↔ R q=1 := by
        conv_lhs => rhs; rw [←mul_one ((1-q)^n)]
        exact mul_right_inj' p.ne'
      have b : (1-q)^n<(1-q)^n*R q ↔ 1<R q := by
        conv_lhs => lhs; rw [←mul_one ((1-q)^n)]
        exact mul_lt_mul_iff_right₀ p
      exact ⟨a.trans cmp.1,b.trans cmp.2⟩
    rcases le_total q z with lo|hi
    · have l := up (show 0∈Icc (0:ℝ) z from ⟨le_rfl,hz.1.le⟩) ⟨h.1.le,lo⟩ h.1
      rw [r0] at l; exact ⟨iff_of_false l.ne' (lo.trans_lt zl).ne,iff_of_true l (lo.trans_lt zl)⟩
    · have a := down.eq_iff_eq ⟨hi,h.2.le⟩ ht
      have c := down.lt_iff_gt ht ⟨hi,h.2.le⟩; rw [eq] at a c; exact ⟨a.trans eq_comm,c⟩
  refine ⟨hz,up,down,⟨t,⟨⟨zl,tr⟩,test⟩,fun u h => ?_⟩⟩
  exact ((test u ⟨hz.1.trans h.1.1,h.1.2⟩).1.mp ((h.2 u ⟨hz.1.trans h.1.1,h.1.2⟩).1.mpr rfl))

end MathlibExt.Probability
