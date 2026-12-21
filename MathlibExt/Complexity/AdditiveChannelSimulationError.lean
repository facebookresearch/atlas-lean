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
open Finset
open scoped BigOperators

/-- **Worst-row simulation of additive channels reduces exactly to a convolution fit.**
On a finite abelian group consider two channels that add noises of laws $p$ and $q$.
Among all stochastic postprocessors of the first channel, the least worst-input total
variation error equals the distance of $q$ to the mixtures of translates of $p$. One
additive postprocessor attains this value on every input. In fact each stochastic
postprocessor admits an additive replacement whose common error is no larger than its
*average* row error. This includes singular channels and noises with missing atoms.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 1.24 and Proposition 1.25, p. 30, describe cube convolution
and its averaging interpretation. The optimal postprocessing error for finite additive noise
channels is proved here. -/
theorem additive_channel_simulation_error {G : Type*} [Fintype G] [AddCommGroup G]
    (p q : G → ℝ) (hp : ∀ i, 0 ≤ p i) (mp : (∑ i, p i) = 1)
    (hq : ∀ i, 0 ≤ q i) (mq : (∑ i, q i) = 1) :
    let law := fun r : G → ℝ => (∀ i,0≤r i) ∧ (∑ i,r i)=1
    let T := fun (K : G → G → ℝ) x y => ∑ z,p (z-x)*K z y
    let add := fun (r : G → ℝ) x y => r (y-x)
    let conv := fun r y => ∑ z,p z*r (y-z)
    let row := fun K x => (∑ y,|T K x y-q (y-x)|)/2
    let err := fun r => (∑ y,|conv r y-q y|)/2
    (∀ K,(∀ x,law (K x)) → ∃ r,law r ∧ (∀ x,row (add r) x=err r) ∧
      err r≤(∑ x,row K x)/(Fintype.card G:ℝ)) ∧
      ∃ r,law r ∧ (∀ x,row (add r) x=err r) ∧ (∀ s,law s → err r≤err s) ∧
        (∀ K,(∀ x,law (K x)) → ∃ x,err r≤row K x) ∧
        (err r=0 ↔ ∃ s,law s ∧ conv s=q) ∧ law (conv r) := by
  classical
  intro law T add conv row err
  let N := (Fintype.card G:ℝ); have pos : 0<N := Nat.cast_pos.mpr Fintype.card_pos
  have shift (f : G → ℝ) (x : G) : (∑ y,f (y+x))=∑ y,
    f y := Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)
  have shift' (f : G → ℝ) (x : G) : (∑ y,f (y-x))=∑ y,f y := by
    simpa only [sub_eq_add_neg] using shift f (-x)
  have tr K x y : T K x (y+x)=∑ z,p z*K (z+x) (y+x) := by
    dsimp only [T]; rw [←shift (fun z => p (z-x)*K z (y+x)) x]; simp
  have aligned K x : row K x=(∑ y,|T K x (y+x)-q y|)/2 := by
    dsimp only [row]; rw [←shift (fun y => |T K x y-q (y-x)|) x]; simp
  have same r x : row (add r) x=err r := by
    rw [aligned]; simp only [tr,add,add_sub_add_right_eq_sub,err,conv]
  have sym K (ok : ∀ x,law (K x)) : ∃ r,law r ∧ (∀ x,row (add r) x=err r) ∧ err r≤(∑ x,
    row K x)/N := by
    let r := fun t => (∑ z,K z (t+z))/N
    have good : law r:= by
      refine ⟨fun t => div_nonneg (sum_nonneg fun z _ => (ok z).1 _) pos.le,?_⟩
      dsimp only [r]; rw [←sum_div,sum_comm]; simp_rw [shift,(ok _).2]; simp [N]
    have avg y : conv r y=(∑ x,T K x (y+x))/N := by
      dsimp only [conv,r]; simp_rw [tr,mul_div_assoc',mul_sum,←sum_div]; congr 1
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro z _; rw [←shift (fun a => p z*K a ((y-z)+a)) z]
      apply sum_congr rfl; intro i _; congr 2 <;> abel
    have bound y : |conv r y-q y|≤(∑ x,|T K x (y+x)-q y|)/N := by
      have eq : conv r y-q y=(∑ x,(T K x (y+x)-q y))/N := by
        rw [avg,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]; field_simp [pos.ne']; ring
      rw [eq,abs_div,abs_of_pos pos]
      exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) pos.le
    refine ⟨r,good,same r,?_⟩; dsimp only [err]
    apply le_trans (div_le_div_of_nonneg_right (sum_le_sum fun i _ => bound i) (by norm_num))
    simp_rw [aligned,←sum_div]; rw [sum_comm]; ring_nf; rfl
  refine ⟨sym,?_⟩
  let S := Set.Icc (0:G → ℝ) (fun _ => 1) ∩ {r | (∑ i,r i)=1}
  have mem r : r∈S ↔ law r := by
    constructor
    · rintro ⟨h,b⟩; exact ⟨h.1,b⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨a,fun i => (single_le_sum (s := univ) (fun j _ => a j) (mem_univ i)).trans_eq b⟩,b⟩
  have comp : IsCompact S := isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  obtain ⟨r,hr,small⟩ := comp.exists_isMinOn ⟨q,(mem q).mpr ⟨hq,
    mq⟩⟩ (show Continuous err by dsimp only [err,conv]; fun_prop).continuousOn
  have best s (hs : law s) : err r≤err s := small ((mem s).mpr hs)
  refine ⟨r,(mem r).mp hr,same r,best,?_,?_,?_⟩
  · intro K valid; obtain ⟨s,hs,_,le⟩ := sym K valid
    obtain ⟨x,_,top⟩ := exists_max_image univ (row K) univ_nonempty
    have h := sum_le_sum (fun i hi => top i hi)
    have cap : (∑ i,row K i)≤row K x*N := by simpa [N,mul_comm] using h
    exact ⟨x,(best _ hs).trans (le.trans ((div_le_iff₀ pos).mpr cap))⟩
  · constructor
    · intro e; refine ⟨r,(mem r).mp hr,?_⟩; funext i
      have z : (∑ y,|conv r y-q y|)=0 := by dsimp only [err] at e; linarith only [e]
      exact sub_eq_zero.mp (abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg
        _)).mp z i (mem_univ _)))
    · rintro ⟨s,hs,id⟩
      exact le_antisymm ((best s hs).trans_eq (by simp [err,
        id])) (div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
  · obtain ⟨nn,mass⟩ := (mem r).mp hr
    refine ⟨fun j => sum_nonneg fun z _ => mul_nonneg (hp z) (nn _),?_⟩
    dsimp only [conv]; rw [sum_comm]; simp_rw [←mul_sum,shift',mass,mul_one,mp]

end MathlibExt.Probability
