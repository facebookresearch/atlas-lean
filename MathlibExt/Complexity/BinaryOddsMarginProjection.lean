/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set

/-- **One odds-preserving table minimizes relative entropy at prescribed binary margins.**
Let the two head probabilities $r,c$ lie strictly between zero and one, and take four
strictly positive reference cells. There is exactly one positive table with the requested
margins and the reference cross-product ratio. For every positive competing table with
those same margins its relative entropy to the reference is the sum of the fitted cost and
its relative entropy to the fit. Equality of costs requires identical tables. Cells are
ordered $(11,10,01,00)$; a common scale on the reference is immaterial.

Source: I. Csiszár and P. C. Shields, *Information Theory and Statistics: A Tutorial*,
Foundations and Trends in Communications and Information Theory 1(4), 2004, Theorem 3.2, p. 442,
and its application to fixed one-dimensional marginals in Section 4, pp. 455–457 (not read;
unverified). This theorem is the two-by-two case. -/
theorem binary_odds_margin_projection (r c A B C D : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Ioo (0 : ℝ) 1) (pa : 0 < A) (pb : 0 < B) (pc : 0 < C) (pd : 0 < D) :
    let lo := max 0 (r+c-1); let hi := min r c
    let d := fun z => 1-r-c+z
    let ratio := fun z => z*d z/((r-z)*(c-z)); let h := A*D/(B*C)
    let term := fun a b : ℝ => a*log (a/b)
    let loss := fun z => term z A+term (r-z) B+term (c-z) C+term (d z) D
    let kl := fun x z => term x z+term (r-x) (r-z)+term (c-x) (c-z)+term (d x) (d z)
    ∃ z∈Ioo lo hi,ratio z=h ∧ (∀ x∈Ioo lo hi,ratio x=h ↔ x=z) ∧
      ∀ x∈Ioo lo hi,loss x=loss z+kl x z ∧ loss z≤loss x ∧ (loss x=loss z ↔ x=z) := by
  intro lo hi d ratio h term loss kl
  have ph : 0<h := div_pos (mul_pos pa pd) (mul_pos pb pc)
  have bounds : lo<hi := max_lt_iff.mpr ⟨lt_min hr.1 hc.1,
    lt_min (by linarith only [hc.2]) (by linarith only [hr.2])⟩
  have plus x (hx : x∈Ioo lo hi) : 0<x ∧ 0<r-x ∧ 0<c-x ∧ 0<d x := by
    have l := max_lt_iff.mp hx.1; have u := lt_min_iff.mp hx.2
    dsimp only [d]; exact ⟨l.1,sub_pos.mpr u.1,sub_pos.mpr u.2,by linarith only [l.2]⟩
  let F := fun x => x*d x-h*((r-x)*(c-x))
  have left : F lo<0 := by
    have eq : lo*d lo=0 := by
      dsimp only [lo,d]; rcases le_total 0 (r+c-1) with l|l
      · rw [max_eq_right l]; ring
      · rw [max_eq_left l,zero_mul]
    dsimp only [F]; rw [eq,zero_sub]
    exact neg_neg_of_pos (mul_pos ph (mul_pos (sub_pos.mpr (lt_min_iff.mp bounds).1)
      (sub_pos.mpr (lt_min_iff.mp bounds).2)))
  have right : 0<F hi := by
    have eq : (r-hi)*(c-hi)=0 := by dsimp only [hi]; rcases le_total r c with l|l <;> simp [l]
    dsimp only [F]; rw [eq,mul_zero,sub_zero]; have b := max_lt_iff.mp bounds
    exact mul_pos b.1 (by dsimp only [d]; linarith only [b.2])
  obtain ⟨z,mem,zero⟩ := intermediate_value_Icc (f := F) bounds.le (by dsimp [F,d]; fun_prop)
    ⟨left.le,right.le⟩
  have iz : z∈Ioo lo hi := ⟨lt_of_le_of_ne mem.1 (fun e => left.ne (e ▸ zero)),
    lt_of_le_of_ne mem.2 (fun e => right.ne' (e ▸ zero))⟩
  have equivalent x (hx : x∈Ioo lo hi) : ratio x=h ↔ F x=0 := by
    dsimp only [ratio,F]
    rw [div_eq_iff (mul_pos (plus x hx).2.1 (plus x hx).2.2.1).ne',sub_eq_zero]
  have strict : StrictMonoOn F (Ioo lo hi) := by
    intro x hx y hy lt; obtain ⟨px,rx,cx,dx⟩ := plus x hx; obtain ⟨py,ry,cy,dy⟩ := plus y hy
    have dxy : d x<d y := by dsimp [d]; linarith only [lt]
    have a := mul_lt_mul_of_pos_right lt dx; have b := mul_lt_mul_of_pos_left dxy py
    have e := mul_lt_mul_of_pos_right (show r-y<r-x by linarith) cy
    have f := mul_lt_mul_of_pos_left (show c-y<c-x by linarith) rx
    dsimp only [F]; linarith only [a,b,mul_lt_mul_of_pos_left (lt_trans e f) ph]
  have rz := (equivalent z iz).mpr zero
  refine ⟨z,iz,rz,fun x hx => ⟨fun e =>
    strict.injOn hx iz (((equivalent x hx).mp e).trans zero.symm),fun e => e ▸ rz⟩,?_⟩
  intro x hx; obtain ⟨px,rx,cx,dx⟩ := plus x hx; obtain ⟨pz,rz',cz,dz⟩ := plus z iz
  have logs := congrArg log rz; dsimp only [ratio,h] at logs
  simp only [log_div (mul_pos pz dz).ne' (mul_pos rz' cz).ne',
    log_div (mul_pos pa pd).ne' (mul_pos pb pc).ne',log_mul pz.ne' dz.ne',
    log_mul rz'.ne' cz.ne',log_mul pa.ne' pd.ne',log_mul pb.ne' pc.ne'] at logs
  have eq : loss x=loss z+kl x z := by
    dsimp only [loss,term,kl]
    simp only [log_div px.ne' pa.ne',log_div pz.ne' pa.ne',log_div rx.ne' pb.ne',
      log_div rz'.ne' pb.ne',log_div cx.ne' pc.ne',log_div cz.ne' pc.ne',log_div dx.ne' pd.ne',
      log_div dz.ne' pd.ne',log_div px.ne' pz.ne',log_div rx.ne' rz'.ne',
      log_div cx.ne' cz.ne',log_div dx.ne' dz.ne']
    dsimp only [d] at *; linear_combination (x-z)*logs
  have lower a b (ha : 0<a) (hb : 0<b) : a-b≤term a b ∧ (a-b=term a b → a=b) := by
    have ident : term a b-(a-b)=a*(b/a-1-log (b/a)) := by
      dsimp only [term]; rw [log_div ha.ne' hb.ne',log_div hb.ne' ha.ne']; field_simp; ring
    have pos := div_pos hb ha; have bound := log_le_sub_one_of_pos pos
    refine ⟨sub_nonneg.mp (ident ▸ mul_nonneg ha.le (sub_nonneg.mpr bound)),?_⟩
    intro e; by_contra ne
    have lt := log_lt_sub_one_of_pos pos (fun q => ne ((div_eq_one_iff_eq ha.ne').mp q).symm)
    have := mul_pos ha (sub_pos.mpr lt); linarith only [ident,e,this]
  have a := lower x z px pz; have b := lower (r-x) (r-z) rx rz'
  have c' := lower (c-x) (c-z) cx cz; have d' := lower (d x) (d z) dx dz
  have nn : 0≤kl x z := by
    dsimp only [kl]; have h := d'.1; dsimp only [d] at h ⊢; linarith only [a.1,b.1,c'.1,h]
  refine ⟨eq,by linarith only [eq,nn],⟨?_,fun e => e ▸ rfl⟩⟩; intro same; apply a.2
  have h := d'.1; dsimp only [kl,d] at h eq; linarith only [same,eq,a.1,b.1,c'.1,h]

end MathlibExt.Probability
