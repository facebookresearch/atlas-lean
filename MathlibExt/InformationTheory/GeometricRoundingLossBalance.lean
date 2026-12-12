/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open Real MeasureTheory

/-- **Geometric-grid rounding has different optimal cuts for two relative error criteria.**
A positive value has uniform logarithm between adjacent grid levels $1,b$ with $b>1$.
Round it to one below cutoff $c$, otherwise to $b$. For the output-to-input ratio the mean,
second moment and mean reciprocal are explicit. The arithmetic midpoint uniquely minimizes
mean squared relative error; the geometric midpoint uniquely minimizes the worse of the
forward and reciprocal mean factors. The two optimal cutoffs are strictly distinct.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (uniform coordinates).
Proved here: the two loss-optimal quantizer cuts for a uniform log-coordinate.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem geometric_rounding_loss_balance (b : ℝ) (hb : 1 < b) :
    let L := log b
    let M := fun (c : ℝ) (j : ℕ) => ((∫ u in (0:ℝ)..log c,exp (-(j:ℝ)*u))+
      b^j*(∫ u in log c..L,exp (-(j:ℝ)*u)))/L
    let I := fun c : ℝ => ((∫ u in (0:ℝ)..log c,exp u)+(∫ u in log c..L,exp u)/b)/L
    let risk := fun c => M c 2-2*M c 1+1; let worst := fun c => max (M c 1) (I c)
    let a := (1+b)/2; let g := sqrt b
    g<a ∧ ∀ c∈Set.Icc (1:ℝ) b,M c 1=(b-1)/(c*L) ∧ M c 2=(b^2-1)/(2*c^2*L) ∧
      I c=c*(b-1)/(b*L) ∧ risk c-risk a=(b^2-1)/(2*L)*(1/c-1/a)^2 ∧
      (risk c=risk a ↔ c=a) ∧ worst g≤worst c ∧ (worst g=worst c ↔ c=g) := by
  intro L M I risk worst a g
  have bp := zero_lt_one.trans hb; have lp : 0<L := log_pos hb
  have gp : 0<g := sqrt_pos.mpr bp; have gs : g^2=b := sq_sqrt bp.le
  have gt : 1<g := by nlinarith only [gp,gs,hb]
  have ap : 0<a := by dsimp only [a]; positivity
  have mom (z : ℝ) (zp : 0<z) : M z 1=(b-1)/(z*L) ∧ M z 2=(b^2-1)/(2*z^2*L) ∧
      I z=z*(b-1)/(b*L) := by
    have int k (kn : k≠(0:ℝ)) (u v : ℝ) : (∫ s in u..v,exp (k*s))=(exp (k*v)-exp (k*u))/k := by
      rw [intervalIntegral.integral_comp_mul_left exp kn,integral_exp]; simp; ring
    have two x (xp : 0<x) : exp (-(2:ℝ)*log x)=1/x^2 := by
      rw [neg_mul,exp_neg,two_mul,exp_add,exp_log xp]; ring
    dsimp only [M,I,L]; simp only [Nat.cast_one,Nat.cast_ofNat,pow_one]
    rw [int _ (by norm_num : (-1:ℝ)≠0),int _ (by norm_num : (-1:ℝ)≠0),
      int _ (by norm_num : (-2:ℝ)≠0),int _ (by norm_num : (-2:ℝ)≠0),integral_exp,integral_exp]
    rw [two _ zp,two _ bp]; simp only [mul_zero,exp_zero,neg_one_mul,exp_neg,exp_log zp,exp_log bp]
    constructor <;> first | constructor <;> field_simp <;> ring | field_simp; ring
  have less : g<a := by dsimp only [a]; nlinarith only [sq_pos_of_pos (sub_pos.mpr gt),gs]
  refine ⟨less,?_⟩; intro c hc; have cp := zero_lt_one.trans_le hc.1
  obtain ⟨m,s,i⟩ := mom c cp; have ma := mom a ap; have mg := mom g gp
  have coeff : 0<(b^2-1)/(2*L) := div_pos
    (by nlinarith only [mul_pos (sub_pos.mpr hb) (by linarith : 0<b+1)]) (by positivity)
  have gap : risk c-risk a=(b^2-1)/(2*L)*(1/c-1/a)^2 := by
    dsimp only [risk]; rw [m,s,ma.1,ma.2.1]; dsimp only [a]; field_simp; ring
  have balance : M g 1=I g := by
    rw [mg.1,mg.2.2]; field_simp; nlinarith only [gs,congrArg (fun z : ℝ => (b-1)*z) gs]
  have best : c≠g → worst g<worst c := by
    intro ne; rcases lt_or_gt_of_ne ne with l|r
    · dsimp only [worst]; rw [max_eq_left balance.ge]; apply lt_of_lt_of_le _ (le_max_left _ _)
      rw [mg.1,m]
      exact div_lt_div_of_pos_left (sub_pos.mpr hb) (mul_pos cp lp)
        (mul_lt_mul_of_pos_right l lp)
    · dsimp only [worst]; rw [max_eq_right balance.le]; apply lt_of_lt_of_le _ (le_max_right _ _)
      rw [mg.2.2,i]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right r (sub_pos.mpr hb)) (mul_pos bp lp)
  refine ⟨m,s,i,gap,?_,?_,?_⟩
  · constructor
    · intro eq; rw [eq,sub_self] at gap; have z := (mul_eq_zero.mp gap.symm).resolve_left coeff.ne'
      have e := sub_eq_zero.mp (sq_eq_zero_iff.mp z); field_simp at e; linarith only [e]
    · rintro rfl; rfl
  · by_cases eq : c=g
    · rw [eq]
    · exact (best eq).le
  · constructor
    · intro eq; by_contra ne; exact (best ne).ne eq
    · rintro rfl; rfl

end InformationTheory
