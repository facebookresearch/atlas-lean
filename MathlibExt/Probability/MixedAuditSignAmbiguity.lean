/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic

/-!
# Near-disjoint positive laws under mixed mass and log audits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference using events. The joint sign
condition and amplification for simultaneous mass and log observations are local.
-/

@[expose] public section

namespace MathlibExt.Probability.MixedAuditSignAmbiguity
open Finset Real

private theorem masses {I : Type*} [Fintype I] (h : I → ℝ) (mass : ∑ i, h i = 0) (nz : h ≠ 0) :
    0 < (∑ i,max (h i) 0) ∧ (∑ i,max (h i) 0)=∑ i,max (-(h i)) 0 := by
  have diff (i) : max (h i) 0-max (-(h i)) 0=h i := by grind
  have eq := sum_congr (s₁:=(univ : Finset I)) rfl (fun i _ ↦ diff i)
  rw [sum_sub_distrib,mass] at eq; refine ⟨?_,by linarith⟩
  by_contra! fail
  have z : (∑ i,max (h i) 0)=0 := fail.antisymm (sum_nonneg (fun _ _ ↦ le_max_right ..))
  have z' : (∑ i,max (-(h i)) 0)=0 := by linarith
  apply nz; funext i
  have a := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ le_max_right (h j) 0)).1 z i (mem_univ _)
  have b := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ le_max_right (-(h j)) 0)).1 z' i (mem_univ _)
  change h i=0; grind

private theorem separate (δ h z t : ℝ) (dp : 0 < δ)
    (sign : (h = 0 ∧ z = 0) ∨ (0 < h ∧ 0 < z) ∨ (h < 0 ∧ z < 0))
    (large : z ≠ 0 → log (1 + |h| / δ) < t * |z|) :
    ∃ p q : ℝ,0<p ∧ 0<q ∧ p-q=h ∧ log p-log q=t*z ∧ min p q≤δ := by
  rcases sign with ⟨rfl,rfl⟩|sign
  · exact ⟨δ,δ,dp,dp,by ring,by ring,by simp⟩
  have posCase (H Z : ℝ) (hp : 0<H) (go : log (1+H/δ)<t*Z) :
      ∃ x y : ℝ,0<x ∧ 0<y ∧ x-y=H ∧ log x-log y=t*Z ∧ min x y≤δ := by
    let c := exp (t*Z)
    have bigger : 1+H/δ<c := (log_lt_iff_lt_exp (by positivity)).1 go
    have co : 0<c-1 := by linarith only [bigger,div_pos hp dp]
    let y := H/(c-1); have yp : 0<y := div_pos hp co
    have ratio : H / δ < c - 1 := by linarith only [bigger]
    have bound := (div_lt_iff₀ dp).1 ratio
    have cap : y ≤ δ := (div_le_iff₀ co).2 (by linarith only [bound])
    refine ⟨c*y,y,mul_pos (exp_pos _) yp,yp,?_,?_,(min_le_right ..).trans cap⟩
    · calc
        _ = (c-1)*y := by ring
        _ = H := mul_div_cancel₀ _ co.ne'
    · rw [log_mul (exp_pos _).ne' yp.ne',log_exp]; ring
  rcases sign with ⟨hp,zp⟩|⟨hn,zn⟩
  · exact posCase h z hp (by simpa only [abs_of_pos hp,abs_of_pos zp] using large zp.ne')
  · obtain ⟨x,y,xp,yp,gap,lg,cap⟩ := posCase (-h) (-z) (neg_pos.mpr hn)
      (by simpa only [abs_of_neg hn,abs_of_neg zn] using large zn.ne)
    exact ⟨y,x,yp,xp,by linarith,by linarith only [lg],(min_comm y x) ▸ cap⟩

/-- **Sign-compatible invisible directions are exactly the obstruction for mass and log audits.**
On a finite alphabet with strictly positive probabilities, one instrument gives linear
readings of the masses and another gives linear readings of their logarithms. For example
the latter can record log odds contrasts. There are distinct laws with identical readings
exactly when the mass instrument kills a nonzero zero-sum direction and the log instrument
kills a direction with exactly the same signs, including the same zeros. Furthermore,
whenever ambiguity is possible there are indistinguishable positive laws with arbitrarily
small total overlap, the sum of their coordinatewise minima. Their common readings need
not be the readings of an initially proposed rival pair. Normalization must be imposed on
the mass direction; the log direction need not have sum zero. Neither a dimension count
nor independent sign choices for individual instruments suffice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference by observable events. The
joint sign obstruction and amplification to near-disjoint positive laws under mass and log
measurements are local. -/
theorem criterion {I E F : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (A : (I → ℝ) →ₗ[ℝ] E) (B : (I → ℝ) →ₗ[ℝ] F) :
    let pair := fun p q : I → ℝ ↦ (∀ i,0<p i ∧ 0<q i) ∧ (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧
      A p=A q ∧ B (fun i ↦ log (p i))=B (fun i ↦ log (q i))
    let ambiguous := ∃ p q,pair p q ∧ p≠q
    let compatible := ∃ h z : I → ℝ,h≠0 ∧ (∑ i,h i)=0 ∧ A h=0 ∧ B z=0 ∧
      ∀ i,(h i=0 ∧ z i=0) ∨ (0<h i ∧ 0<z i) ∨ (h i<0 ∧ z i<0)
    (ambiguous ↔ compatible) ∧
      (compatible → ∀ ε : ℝ,0<ε → ∃ p q,pair p q ∧ p≠q ∧ (∑ i,min (p i) (q i))<ε) := by
  classical
  intro pair ambiguous compatible
  have forward : ambiguous → compatible := by
    rintro ⟨p,q,⟨pos,pm,qm,a,b⟩,ne⟩
    refine ⟨p-q,(fun i ↦ log (p i))-(fun i ↦ log (q i)),sub_ne_zero.mpr ne,?_,?_,?_,?_⟩
    · simp only [Pi.sub_apply,sum_sub_distrib,pm,qm,sub_self]
    · rw [map_sub,a,sub_self]
    · rw [map_sub,b,sub_self]
    · intro i; simp only [Pi.sub_apply]; rcases lt_trichotomy (p i) (q i) with h|h|h
      · exact Or.inr (Or.inr ⟨sub_neg.mpr h,sub_neg.mpr (log_lt_log (pos i).1 h)⟩)
      · exact Or.inl (by simp [h])
      · exact Or.inr (Or.inl ⟨sub_pos.mpr h,sub_pos.mpr (log_lt_log (pos i).2 h)⟩)
  have strong (ok : compatible) (ε : ℝ) (ep : 0<ε) :
      ∃ p q,pair p q ∧ p≠q ∧ (∑ i,min (p i) (q i))<ε := by
    obtain ⟨h,z,nz,mass,ah,bz,sign⟩ := ok
    let H := ∑ i,max (h i) 0
    obtain ⟨hp,_⟩ := masses h mass nz
    let N : ℝ := Fintype.card I; have nn : 0≤N := by dsimp [N]; positivity
    let δ := ε*H/(N+1); have dp : 0<δ := div_pos (mul_pos ep hp) (by linarith)
    let need := fun i ↦ log (1+|h i|/δ)/|z i|
    let t := 1+∑ i,|need i|
    have big (i) (zi : z i≠0) : log (1+|h i|/δ)<t*|z i| := by
      apply (div_lt_iff₀ (abs_pos.mpr zi)).1
      change need i<t
      have e := single_le_sum (s:=univ) (fun j _ ↦ abs_nonneg (need j)) (mem_univ i)
      dsimp only [t]; linarith only [e,le_abs_self (need i)]
    choose x y props using fun i ↦ separate δ (h i) (z i) t dp (sign i) (big i)
    let Z := ∑ i,x i
    have gap (i) : x i-y i=h i := (props i).2.2.1
    have logs (i) : log (x i)-log (y i)=t*z i := (props i).2.2.2.1
    have norm : (∑ i,y i)=Z := by
      have e := sum_congr (s₁:=univ) rfl (fun i _ ↦ gap i)
      rw [sum_sub_distrib,mass] at e
      dsimp [Z]
      linarith
    have hz : H≤Z := sum_le_sum (fun i _ ↦ max_le (by linarith only [gap i,(props i).2.1])
        (props i).1.le)
    have zp : 0<Z := hp.trans_le hz
    let p := fun i ↦ x i/Z; let q := fun i ↦ y i/Z
    have md : p-q = Z⁻¹ • h := by
      funext i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,p,q,←sub_div,gap]
      ring
    have ld : (fun i ↦ log (p i))-(fun i ↦ log (q i))=t • z := by
      funext i
      simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,p,q,log_div (props i).1.ne'
          zp.ne',log_div (props i).2.1.ne' zp.ne']
      linarith only [logs i]
    refine ⟨p,q,⟨fun i ↦ ⟨div_pos (props i).1 zp,div_pos (props i).2.1 zp⟩,?_,?_,?_,?_⟩,?_,?_⟩
    · simp only [p,←sum_div]; exact div_self zp.ne'
    · simp only [q,←sum_div,norm,div_self zp.ne']
    · apply sub_eq_zero.mp; rw [←map_sub,md,map_smul,ah,smul_zero]
    · apply sub_eq_zero.mp; rw [←map_sub,ld,map_smul,bz,smul_zero]
    · intro e; apply nz; funext i; have f := congrFun e i
      change x i/Z=y i/Z at f
      exact (gap i).symm.trans (sub_eq_zero.mpr ((div_left_inj₀ zp.ne').mp f))
    · have cap : (∑ i,min (p i) (q i))≤N*δ/Z := by
        calc
          _ ≤ ∑ _i : I, δ/Z := by
            apply sum_le_sum; intro i _
            change min (x i/Z) (y i/Z) ≤ δ/Z
            rw [min_div_div_right zp.le]
            exact div_le_div_of_nonneg_right (props i).2.2.2.2 zp.le
          _ = _ := by simp [N]; ring
      apply cap.trans_lt; apply (div_lt_iff₀ zp).2; dsimp [δ]
      have posN : 0<N+1 := by linarith
      calc
        _ < ε*H := by rw [mul_div_assoc',div_lt_iff₀ posN]; nlinarith only [mul_pos ep hp]
        _ ≤ _ := mul_le_mul_of_nonneg_left hz ep.le
  refine ⟨⟨forward,?_⟩,strong⟩
  intro h
  obtain ⟨p,q,ok,ne,_⟩ := strong h 1 zero_lt_one
  exact ⟨p,q,ok,ne⟩

end MathlibExt.Probability.MixedAuditSignAmbiguity
