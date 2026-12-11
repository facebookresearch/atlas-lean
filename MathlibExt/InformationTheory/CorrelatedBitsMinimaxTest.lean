/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace InformationTheory

open Set

/-- **The minimax test for dependence of two fair bits equalizes its two errors.**
Under the null two fair bits are independent; under the alternative they have fair marginals
and mismatch probability $0\le d<1/2$. Among all randomized tests of the pair, the smallest
worst error is $1/(3-2d)$. Every optimizer accepts the null on both mismatches. On equal
pairs its two acceptance probabilities must average $(1-2d)/(3-2d)$. Thus a test using only
the equality indicator suffices, although the optimizer need not be unique on the diagonal.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part III, Exercise III.2(b,e), p. 329, asks for a sufficient statistic
and the minimax operating point of this fair-bit experiment. The value and characterization
of every minimizing rule are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem correlated_bits_minimax_test {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1 / 2) :
    let ok := fun f : Bool → Bool → ℝ => ∀ x y, f x y ∈ Icc (0 : ℝ) 1
    let diag := fun f : Bool → Bool → ℝ => (f true true + f false false) / 2
    let off := fun f : Bool → Bool → ℝ => (f true false + f false true) / 2
    let e₀ := fun f => 1 - (diag f + off f) / 2
    let e₁ := fun f => (1-d) * diag f + d * off f
    let v := 1 / (3-2*d)
    let r := (1-2*d) / (3-2*d)
    let T := fun x y : Bool => if x = y then r else 1
    1 / 3 ≤ v ∧ ok T ∧ e₀ T = v ∧ e₁ T = v ∧
      IsLeast {s : ℝ | ∃ f, ok f ∧ max (e₀ f) (e₁ f) = s} v ∧
      ∀ f, ok f → (max (e₀ f) (e₁ f) = v ↔
        f true false = 1 ∧ f false true = 1 ∧ diag f = r) := by
  intro ok diag off e₀ e₁ v r T
  have den : 0 < 3-2*d := by linarith
  have vr : v * (3-2*d) = 1 := div_mul_cancel₀ _ den.ne'
  have rr : r * (3-2*d) = 1-2*d := div_mul_cancel₀ _ den.ne'
  have r0 : 0 ≤ r := div_nonneg (by linarith) den.le
  have r1 : r ≤ 1 := (div_le_one den).mpr (by linarith)
  have eq0 : 1-(r+1)/2=v := by dsimp only [v,r];field_simp [den.ne'];ring
  have eq1 : (1-d)*r+d=v := by
    apply (mul_left_inj' den.ne').mp
    rw [add_mul,mul_assoc,rr,vr];ring
  have tf : ok T := fun x y => by dsimp only [T];split_ifs <;> first | exact ⟨r0,r1⟩ | norm_num
  have gt : diag T=r := by simp [diag,T]
  have ot : off T=1 := by norm_num [off,T]
  have et0 : e₀ T=v := by dsimp only [e₀];rw [gt,ot,eq0]
  have et1 : e₁ T=v := by dsimp only [e₁];rw [gt,ot,mul_one,eq1]
  have forced (f : Bool → Bool → ℝ) (hf : ok f) (l : e₀ f ≤ v) (h : e₁ f ≤ v) :
      f true false = 1 ∧ f false true = 1 ∧ diag f = r := by
    have h01 := (hf true false).2
    have h10 := (hf false true).2
    have o : off f ≤ 1 := by dsimp only [off];linarith
    change 1-(diag f+off f)/2 ≤ v at l
    change (1-d)*diag f+d*off f ≤ v at h
    have ha : r+1-off f ≤ diag f := by linarith only [l,eq0]
    have hb := mul_le_mul_of_nonneg_left ha (show 0≤1-d by linarith)
    have gap : (1-2*d)*(1-off f) ≤ 0 := by nlinarith only [h,eq1,hb]
    have eo : off f = 1 := by
      by_contra ne
      exact (not_lt_of_ge gap) (mul_pos (by linarith) (sub_pos.mpr (lt_of_le_of_ne o ne)))
    have ed : diag f = r := by
      rw [eo] at ha h
      apply le_antisymm _ (by linarith only [ha])
      exact (le_of_mul_le_mul_left (a := 1-d) (by linarith only [h,eq1]) (by linarith))
    dsimp only [off] at eo
    exact ⟨by linarith,by linarith,ed⟩
  have converse (f : Bool → Bool → ℝ) (h : f true false=1 ∧ f false true=1 ∧ diag f=r) :
      max (e₀ f) (e₁ f)=v := by
    have of' : off f=1 := by dsimp only [off];rw [h.1,h.2.1];norm_num
    dsimp only [e₀,e₁];rw [h.2.2,of',eq0,mul_one,eq1,max_self]
  have lb : 1/3 ≤ v := (le_div_iff₀ den).mpr (by linarith only [hd])
  refine ⟨lb,tf,et0,et1,⟨⟨T,tf,by rw [et0,et1,max_self]⟩,?_⟩,?_⟩
  · rintro _ ⟨f,hf,rfl⟩
    by_contra! low
    have eq := converse f (forced f hf ((le_max_left ..).trans low.le)
      ((le_max_right ..).trans low.le))
    exact low.ne eq
  · intro f hf;constructor
    · intro e;exact forced f hf ((le_max_left ..).trans_eq e) ((le_max_right ..).trans_eq e)
    · exact converse f

end InformationTheory
