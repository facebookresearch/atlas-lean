/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **An unbiased accuracy gap when auditing stops at a fixed number of disagreements.**
A comparison has three outcomes: agreement, a win for the first rule, or a win for the
second. Let $d$ be the discordance probability and $u$ the first rule’s win fraction among
discordances. Stop at $r\ge2$ discordances, after $n$ additional agreement trials. The signed
win fraction among those $r$ cases, multiplied by $(r-1)/(n+r-1)$, is unbiased for the
unconditional gap $d(2u-1)$. Replacing that factor by the observed discordance fraction
$r/(n+r)$ strictly overestimates $d$ on average when $0<d<1$. The expected signed gap is
thus inflated in magnitude unless the two rules are equally accurate.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.7, p. 662 (Bernoulli estimation).
Proved here: the stopped, disagreement-only audit correction and the naive bias.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem disagreement_stop_unbiased_gap (k : ℕ) (d u : ℝ) (hd : d ∈ Set.Ioo 0 1) :
    let r := k+2
    let W := fun n : ℕ => ((n+k+1).choose (k+1):ℝ)*d^r*(1-d)^n
    let B := fun n : ℕ => (k+1:ℝ)/(n+k+1:ℝ)
    let A := fun n : ℕ => (r:ℝ)/(n+r:ℝ)
    let sign : ℕ → (ℝ → ℝ) → ℝ := fun j => Nat.rec (fun g : ℝ → ℝ => g 0)
      (fun _ E g => u*E (fun x => g (x+1))+(1-u)*E (fun x => g (x-1))) j
    HasSum W 1 ∧ HasSum (fun n => W n*sign r (fun x => B n*x/r)) (d*(2*u-1)) ∧
      d<(∑' n,W n*A n) ∧ HasSum (fun n => W n*sign r (fun x => A n*x/r))
        ((∑' n,W n*A n)*(2*u-1)) := by
  intro r W B A sign
  have rp : 0<(r:ℝ) := by dsimp [r]; positivity
  have qn : 0<1-d := sub_pos.mpr hd.2
  have ng : ‖1-d‖<1 := by rw [Real.norm_eq_abs,abs_of_pos qn]; linarith only [hd.1]
  have norm (j : ℕ) : HasSum (fun n : ℕ => ((n+j).choose j:ℝ)*d^(j+1)*(1-d)^n) 1 := by
    convert (hasSum_choose_mul_geometric_of_norm_lt_one j ng).mul_left (d^(j+1)) using 1
    · funext n; ring
    · rw [sub_sub_cancel]; field_simp [hd.1.ne']
  have law : HasSum W 1 := by simpa [W,r,Nat.add_assoc] using norm (k+1)
  have first : HasSum (fun n => W n*B n) d := by
    convert (norm k).mul_left d using 1
    · funext n; have choose := Nat.add_one_mul_choose_eq (n+k) k
      have eq : ((n+k+1).choose (k+1):ℝ)*(k+1:ℝ)=(n+k+1:ℝ)*((n+k).choose k:ℝ) := by
        exact_mod_cast choose.symm
      dsimp only [W,B,r]; field_simp; rw [pow_succ d (k+1)]; linear_combination d^(k+1)*d*eq
    · ring
  have moment (j : ℕ) (a b : ℝ) : sign j (fun x => a*x+b)=b+a*j*(2*u-1) := by
    induction j generalizing b with
    | zero => simp [sign]
    | succ j ih =>
      change u*sign j (fun x => a*(x+1)+b)+(1-u)*sign j (fun x => a*(x-1)+b)=_
      simp_rw [show ∀ x:ℝ,a*(x+1)+b=a*x+(a+b) by intro; ring,
        show ∀ x:ℝ,a*(x-1)+b=a*x+(b-a) by intro; ring,ih]; push_cast; ring
  have readout a : sign r (fun x => a*x/r)=a*(2*u-1) := by
    simp_rw [show ∀ x : ℝ,a*x/r=(a/r)*x+0 by intro; ring]; rw [moment r (a/r) 0,zero_add]
    field_simp [rp.ne']
  have wpos n : 0<W n := by
    have coeff : 0 < ((n+k+1).choose (k+1):ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    exact mul_pos (mul_pos coeff (pow_pos hd.1 _)) (pow_pos qn _)
  have le n : B n≤A n := by
    dsimp only [B,A,r]; push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith
  have upper n : A n≤1 :=
    (div_le_one (by positivity : 0<(n:ℝ)+r)).mpr (by linarith only [Nat.cast_nonneg (α:=ℝ) n])
  have sm : Summable (fun n => W n*A n) := law.summable.of_nonneg_of_le
    (fun n => mul_nonneg (wpos n).le (by dsimp [A]; positivity))
    (fun n => mul_le_of_le_one_right (wpos n).le (upper n))
  have strict : d<∑' n,W n*A n := by
    rw [←first.tsum_eq]
    apply Summable.tsum_lt_tsum (i:=1) (fun n => mul_le_mul_of_nonneg_left (le n) (wpos n).le) _
      first.summable sm
    apply mul_lt_mul_of_pos_left _ (wpos 1); dsimp [B,A,r]; push_cast
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr; nlinarith
  refine ⟨law,?_,strict,?_⟩
  · simp_rw [readout,←mul_assoc]; exact first.mul_right _
  · simp_rw [readout,←mul_assoc]; exact sm.hasSum.mul_right _

end InformationTheory
