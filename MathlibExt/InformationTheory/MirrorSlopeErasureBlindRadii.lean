/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Mirrored derivative probes after symmetric value erasures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan evaluates polynomial words at field points. Real
symmetric anchors and derivative probes on the two-dimensional residual space are additional
measurements.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.MirrorSlopeErasureBlindRadii
open Finset Polynomial

/-- **Scaled logarithmic slope of the symmetric anchor product.**
Positive elements of $S$ are squared radii of pairs of interpolation keys.
At squared test radius $z$ away from $S$, this sum is the logarithmic
derivative of the anchor product, multiplied by the signed test key.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan uses polynomial evaluations for coding. The extra
probes here report derivatives at two opposite keys. -/
noncomputable def meter (S : Finset ℝ) (z : ℝ) := ∑ u∈S,2*z/(z-u)

private theorem calcMeter (S : Finset ℝ) (t : ℝ) (away : t ^ 2 ∉ S) :
    let P : ℝ[X] := ∏ u∈S,(X^2-C u)
    t*P.derivative.eval t=P.eval t*meter S (t^2) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [meter]
  | @insert u S hu ih =>
    intro P; obtain ⟨ne,rest⟩ := not_or.mp (fun h ↦ away (mem_insert.mpr h))
    specialize ih rest; dsimp only at ih
    simp only [P,prod_insert hu,derivative_mul,derivative_sub,derivative_X_pow,derivative_C,
      sub_zero,eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_C,meter,sum_insert hu,Nat.cast_ofNat,
      Nat.reduceSub,pow_one] at ⊢
    dsimp only [meter] at ih
    have can : (t^2-u)*(2*t^2/(t^2-u))=2*t^2 := by field_simp [sub_ne_zero.mpr ne]
    linear_combination (t^2-u)*ih-(eval t (∏ x∈S,(X^2-C x)))*can

private theorem blind (S : Finset ℝ) (t a b : ℝ) (nt : t ≠ 0) (away : t ^ 2 ∉ S) :
    let P : ℝ[X] := ∏ u∈S,(X^2-C u); let W := P*(C a+C b*X)
    W.derivative.eval t=0 ↔ meter S (t^2)*a+t*b*(1+meter S (t^2))=0 := by
  classical
  intro P W; have nz : P.eval t≠0 := by
    dsimp only [P]; rw [eval_prod]; apply prod_ne_zero_iff.mpr; intro u hu
    simpa using (sub_ne_zero.mpr (fun e ↦ away (e ▸ hu)) : t^2-u≠0)
  have id : t*W.derivative.eval t=P.eval t*(meter S (t^2)*a+t*b*(1+meter S (t^2))) := by
    dsimp only [W]
    simp only [derivative_mul,derivative_add,derivative_C,zero_mul,zero_add,derivative_X,
      mul_one,eval_add,eval_mul,eval_C,eval_X]; linear_combination (a+b*t)*calcMeter S t away
  exact ⟨fun h ↦ (mul_eq_zero.mp (id.symm.trans (by rw [h,mul_zero]))).resolve_left nz,
    fun h ↦ (mul_eq_zero.mp (id.trans (by rw [h,mul_zero]))).resolve_left nt⟩

/-- **Each internal anchor gap contains two distinct slope-blind radii in a fixed order.**
Let the finite set of squared anchor radii be positive. Choose two of its
members $l<h$ with no member strictly between them. There are unique squared
radii $e,o$ in that open gap with meter zero and minus one, respectively,
and $e<o$. At any positive radius $t$ whose square is inside the gap, both
slopes of $P(X)(a+bX)$ vanish precisely when its constant correction vanishes
or $t^2=e$, and its linear correction vanishes or $t^2=o$. Here $P$ is the
product of $X^2-u$ over the anchors $u$; the two readings are at $t,-t$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.3, Construction 5.14, p. 139. Vadhan evaluates the symbols of a polynomial word. This
classification concerns the two correction directions left after fixing symmetric anchor values.
-/
theorem separated (S : Finset ℝ) (l h : ℝ) (lo : l ∈ S) (hi : h ∈ S) (lh : l < h)
    (pos : ∀ u ∈ S, 0 < u) (gap : ∀ u ∈ S, u ≤ l ∨ h ≤ u) :
    ∃ e∈Set.Ioo l h,∃ o∈Set.Ioo l h,e<o ∧
      (∀ z∈Set.Ioo l h,(meter S z=0 ↔ z=e) ∧ (meter S z= -1 ↔ z=o)) ∧
      ∀ t>0,t^2∈Set.Ioo l h → ∀ a b : ℝ,
        let W : ℝ[X] := (∏ u∈S,(X^2-C u))*(C a+C b*X)
        (W.derivative.eval t=0 ∧ W.derivative.eval (-t)=0 ↔ (a=0 ∨ t^2=e) ∧ (b=0 ∨ t^2=o)) := by
  classical
  have anti : StrictAntiOn (meter S) (Set.Ioo l h) := by
    intro x hx y hy xy; apply sum_lt_sum_of_nonempty ⟨l,lo⟩; intro u hu
    have s : 0<(x-u)*(y-u) := by
      rcases gap u hu with le|le
      · exact mul_pos (by linarith [hx.1]) (by linarith [hy.1])
      · exact mul_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hy.2])
    apply (mul_lt_mul_iff_left₀ s).mp; have x0 : x-u≠0 := (mul_ne_zero_iff.mp s.ne').1
    have y0 : y-u≠0 := (mul_ne_zero_iff.mp s.ne').2
    rw [show 2*y/(y-u)*((x-u)*(y-u))=2*y*(x-u) by field_simp [y0],
        show 2*x/(x-u)*((x-u)*(y-u))=2*x*(y-u) by field_simp [x0]]
    nlinarith only [mul_pos (pos u hu) (sub_pos.mpr xy)]
  let T := (S.erase l).erase h; let K := meter T
  have no i (mem : i∈T) (z : ℝ) (hz : z∈Set.Icc l h) : z-i≠0 := by
    obtain ⟨nh,mem⟩ := mem_erase.mp mem; obtain ⟨nl,mem⟩ := mem_erase.mp mem
    rcases gap i mem with le|le
    · intro eq; apply nl; linarith only [eq,le,hz.1]
    · intro eq; apply nh; linarith only [eq,le,hz.2]
  have root (c : ℝ) : ∃ z∈Set.Ioo l h,meter S z=c := by
    let F := fun z ↦ (z-l)*(h-z)*(K z-c)+2*z*(h-z)-2*z*(z-l)
    have lpos : 0<F l := by dsimp [F]; nlinarith only [mul_pos (pos l lo) (sub_pos.mpr lh)]
    have hneg : F h<0 := by dsimp [F]; nlinarith only [mul_pos (pos h hi) (sub_pos.mpr lh)]
    have cK : ContinuousOn K (Set.Icc l h) := by
      apply continuousOn_finsetSum
      intro i mem
      exact (continuousOn_const.mul continuousOn_id).div (continuousOn_id.sub
          continuousOn_const) (fun z hz ↦ no i mem z hz)
    have cont : ContinuousOn F (Set.Icc l h) := by
      dsimp only [F]; fun_prop
    obtain ⟨z,hz,ez⟩ := intermediate_value_Icc' lh.le cont (show (0:ℝ)∈Set.Icc (F h) (F l) from
        ⟨hneg.le,lpos.le⟩)
    have x := lt_of_le_of_ne hz.1 (fun eq ↦ lpos.ne' (eq ▸ ez))
    have y := lt_of_le_of_ne hz.2 (fun eq ↦ hneg.ne (eq ▸ ez))
    have hh : h∈S.erase l := mem_erase.mpr ⟨lh.ne',hi⟩
    have full : meter S z=K z+2*z/(z-h)+2*z/(z-l) := by
      dsimp [K,T,meter]; rw [sum_erase_add _ _ hh,sum_erase_add _ _ lo]
    refine ⟨z,⟨x,y⟩,?_⟩; rw [full]; dsimp only [F] at ez
    field_simp [(sub_pos.mpr x).ne',(sub_neg.mpr y).ne]; linear_combination -ez
  obtain ⟨e,he,ee⟩ := root 0; obtain ⟨o,ho,eo⟩ := root (-1)
  have ident z (hz : z∈Set.Ioo l h) : (meter S z=0 ↔ z=e) ∧ (meter S z= -1 ↔ z=o) :=
    ⟨⟨fun h ↦ anti.injOn hz he (h.trans ee.symm),fun h ↦ h ▸ ee⟩,⟨fun h ↦ anti.injOn hz ho
        (h.trans eo.symm),fun h ↦ h ▸ eo⟩⟩
  have eoLt : e<o := by by_contra! h; have z := anti.antitoneOn ho he h; linarith only [z,ee,eo]
  refine ⟨e,he,o,ho,eoLt,ident,?_⟩; intro t pt ht a b W
  have away : t^2 ∉ S := fun mem ↦ (gap _ mem).elim (not_le.mpr ht.1) (not_le.mpr ht.2)
  have atNeg := blind S (-t) a b (neg_ne_zero.mpr pt.ne') (by simpa using away)
  have atPos := blind S t a b pt.ne' away; dsimp only at atPos atNeg
  rw [neg_sq] at atNeg; dsimp only [W]; rw [atPos,atNeg,←(ident _ ht).1,←(ident _ ht).2]
  constructor
  · rintro ⟨p,q⟩; have m : meter S (t^2)*a=0 := by linarith only [p,q]
    have n : t*(b*(1+meter S (t^2)))=0 := by linear_combination (p-q)/2
    exact ⟨(mul_eq_zero.mp m).symm,((mul_eq_zero.mp ((mul_eq_zero.mp n).resolve_left
        pt.ne')).imp_right fun h ↦ by linarith)⟩
  · rintro ⟨ha,hb⟩; have x : meter S (t^2)*a=0 := mul_eq_zero.mpr ha.symm
    have y : b*(1+meter S (t^2))=0 := mul_eq_zero.mpr (hb.imp_right fun eq ↦ by rw [eq]; ring)
    constructor <;> first | linear_combination x+t*y | linear_combination x-t*y

end MathlibExt.InformationTheory.MirrorSlopeErasureBlindRadii
