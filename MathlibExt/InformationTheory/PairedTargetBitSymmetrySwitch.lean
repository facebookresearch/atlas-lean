/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **A single bit switches from grouping two targets to distinguishing them at mass one quarter.**
Two disjoint target labels each have mass $p$, $0<p<1/2$; all other labels form a background.
A bit is positive with probabilities $a,b,c$ on the two targets and the background. Fit both
target indicators by their conditional means given the same bit. At nonconstant bit rate $r$,
the smaller squared-risk reduction, divided by $p^2$, is
$\min(|a-r|,|b-r|)^2/[r(1-r)]$. Its maximum is $\max(1,(1-2p)/(2p))$. Away from $p=1/4$,
every maximizing encoder puts the two target deviations on the same side of zero below the
transition and on opposite sides above it. A union flag and a split code with randomized
background attain the two competing bounds.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.62, p. 190, asks about compressing information for regression.
Proved here: the group-or-separate transition for a common one-bit report and two target risks.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem paired_target_bit_symmetry_switch (p : ℝ) (pp : 0 < p) (half : p < 1 / 2) :
    let r := fun a b c : ℝ => p*(a+b)+(1-2*p)*c
    let ok := fun a b c => a∈Icc (0:ℝ) 1 ∧ b∈Icc (0:ℝ) 1 ∧ c∈Icc (0:ℝ) 1 ∧ r a b c∈Ioo (0:ℝ) 1
    let V := fun a b c => (min |a-r a b c| |b-r a b c|)^2/(r a b c*(1-r a b c))
    let B := (1-2*p)/(2*p); let M := max 1 B
    IsGreatest {z : ℝ | ∃ a b c,ok a b c ∧ z=V a b c} M ∧
      ∀ a b c,ok a b c → V a b c=M → p≠1/4 →
        (0≤(a-r a b c)*(b-r a b c) ↔ p<1/4) := by
  intro r ok V B M; have pos : 0<1-2*p := by linarith only [half]
  have pp' : 0<2*p := by positivity
  have sep a b c (yes : ok a b c) :
      (0≤(a-r a b c)*(b-r a b c) → V a b c≤B) ∧
      ((a-r a b c)*(b-r a b c)<0 → V a b c≤1) := by
    rcases yes with ⟨ai,bi,ci,ri⟩; let t := r a b c; let z := min |a-t| |b-t|
    have za : z≤|a-t| := min_le_left _ _; have zb : z≤|b-t| := min_le_right _ _
    have zn : 0≤z := le_min (abs_nonneg _) (abs_nonneg _)
    have den := mul_pos ri.1 (sub_pos.mpr ri.2); change 0<t*(1-t) at den
    have ra : t=p*(a+b)+(1-2*p)*c := rfl
    change (0≤(a-t)*(b-t) → z^2/(t*(1-t))≤B) ∧ ((a-t)*(b-t)<0 → z^2/(t*(1-t))≤1)
    have aux (T : ℝ) (low high : ℝ) (Tn : 0≤T) (Tu : T≤1) (zl : z≤low-T)
        (zh : z≤high-T) (lh : low≤1) (avg : p*(low+high)≤T) : z^2≤B*(T*(1-T)) := by
      have top : z≤1-T := by linarith only [zl,lh]
      have q : z≤B*T := by
        dsimp only [B]; rw [div_mul_eq_mul_div]; apply (le_div_iff₀ pp').mpr
        nlinarith only [avg,mul_nonneg pp.le (sub_nonneg.mpr zl),
          mul_nonneg pp.le (sub_nonneg.mpr zh)]
      nlinarith only [mul_le_mul q top zn (by dsimp only [B]; positivity : 0≤B*T)]
    constructor
    · intro sign; apply (div_le_iff₀ den).mpr
      rcases le_or_gt t a with al|al <;> rcases le_or_gt t b with bl|bl
      · rw [abs_of_nonneg (sub_nonneg.mpr al)] at za; rw [abs_of_nonneg (sub_nonneg.mpr bl)] at zb
        exact aux t a b ri.1.le ri.2.le za zb ai.2 (by nlinarith only [ra,mul_nonneg pos.le ci.1])
      · rw [abs_of_nonneg (sub_nonneg.mpr al)] at za
        have e : a=t := by
          by_contra! q; nlinarith only [sign,
            mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne al (Ne.symm q))) (sub_neg.mpr bl)]
        rw [e,sub_self] at za; have eq := le_antisymm za zn
        rw [eq,zero_pow (by decide : 2≠0)]; exact mul_nonneg (div_pos pos pp').le den.le
      · rw [abs_of_nonneg (sub_nonneg.mpr bl)] at zb
        have e : b=t := by
          by_contra! q; nlinarith only [sign,
            mul_neg_of_neg_of_pos (sub_neg.mpr al) (sub_pos.mpr (lt_of_le_of_ne bl (Ne.symm q)))]
        rw [e,sub_self] at zb; have eq := le_antisymm zb zn
        rw [eq,zero_pow (by decide : 2≠0)]; exact mul_nonneg (div_pos pos pp').le den.le
      · rw [abs_of_nonpos (sub_nonpos.mpr al.le)] at za
        rw [abs_of_nonpos (sub_nonpos.mpr bl.le)] at zb
        have e := aux (1-t) (1-a) (1-b) (sub_nonneg.mpr ri.2.le) (by linarith only [ri.1])
          (by linarith only [za]) (by linarith only [zb]) (by linarith only [ai.1])
          (by nlinarith only [ra,mul_nonneg pos.le (sub_nonneg.mpr ci.2)])
        linarith only [e]
    · intro sign; apply (div_le_one den).mpr
      rcases mul_neg_iff.mp sign with ⟨l,h⟩|⟨l,h⟩
      · rw [abs_of_pos l] at za; rw [abs_of_neg h] at zb
        nlinarith only [mul_le_mul (by linarith only [bi.1,zb] : z≤t)
          (by linarith only [ai.2,za] : z≤1-t) zn ri.1.le]
      · rw [abs_of_neg l] at za; rw [abs_of_pos h] at zb
        nlinarith only [mul_le_mul (by linarith only [ai.1,za] : z≤t)
          (by linarith only [bi.2,zb] : z≤1-t) zn ri.1.le]
  have un : r 1 1 0=2*p := by dsimp only [r]; ring
  have v₀ : V 1 1 0=B := by
    dsimp only [V]; rw [un,min_self,abs_of_pos pos]; dsimp only [B]; field_simp
  have v₁ : V 1 0 (1/2)=1 := by have eq : r 1 0 (1/2)=1/2 := by dsimp only [r]; ring
                                dsimp only [V]; rw [eq]; norm_num
  refine ⟨⟨?_,?_⟩,?_⟩
  · rcases le_total 1 B with h|h
    · refine ⟨1,1,0,?_,(max_eq_right h).trans v₀.symm⟩
      dsimp only [ok]; rw [un]; exact ⟨⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩,
        ⟨le_rfl,zero_le_one⟩,pp',by linarith only [half]⟩
    · refine ⟨1,0,1/2,?_,(max_eq_left h).trans v₁.symm⟩
      have eq : r 1 0 (1/2)=1/2 := by dsimp [r]; ring
      dsimp only [ok]; rw [eq]; norm_num
  · rintro z ⟨a,b,c,yes,rfl⟩; rcases le_or_gt 0 ((a-r a b c)*(b-r a b c)) with h|h
    · exact ((sep _ _ _ yes).1 h).trans (le_max_right _ _)
    · exact ((sep _ _ _ yes).2 h).trans (le_max_left _ _)
  · intro a b c yes hit ne; constructor
    · intro sign; have q := (sep _ _ _ yes).1 sign; rw [hit] at q
      have le := (le_max_left 1 B).trans q; dsimp only [B] at le
      have h := (le_div_iff₀ pp').mp le; exact lt_of_le_of_ne (by linarith only [h]) ne
    · intro low; by_contra! neg; have q := (sep _ _ _ yes).2 neg; rw [hit] at q
      have le := (le_max_right 1 B).trans q; dsimp only [B] at le
      have h := (div_le_iff₀ pp').mp le; linarith

end InformationTheory
