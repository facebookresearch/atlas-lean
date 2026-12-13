/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Real Set Finset
open scoped BigOperators

/-- **A reciprocal annulus exposes the best centered scale mixture for a folded Cauchy pair.**
Normalize shift and scale by their quadratic norm, so $a^2+s^2=1$. Compare the folded law of
equally weighted Cauchy locations at both signs of $a$ to finite mixtures of centered Cauchy
scales. A single interval of magnitudes both attains the largest absolute interval discrepancy
at unit scale and certifies that every other positive mixture is strictly worse. Thus mixing
scales cannot improve on the quadratic-norm scale. CDFs below use the common angular unit,
omitting their common normalizing factor.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(a), pp. 37–38, compares probability laws by event
discrepancies. The folded Cauchy minimax annulus and scale-mixture result are proved here. -/
theorem cauchy_annulus_scale_projection (a s : ℝ) (pa : 0 < a) (ps : s ∈ Ioo (0 : ℝ) 1)
    (unit : a ^ 2 + s ^ 2 = 1) :
    let F := fun x => (arctan ((x+a)/s)+arctan ((x-a)/s))/2
    let G := fun t x => arctan (x/t)
    let l := sqrt (1+s)-sqrt s; let h := sqrt (1+s)+sqrt s
    let E := F h-F l-(G 1 h-G 1 l)
    0<l ∧ l<h ∧ l*h=1 ∧ (∀ x≥0,∀ y≥0,|(F y-F x)-(G 1 y-G 1 x)|≤E) ∧
      ∀ {I : Type*} [Fintype I] (p t : I → ℝ),(∀ i,0<p i ∧ 0<t i) → (∑ i,p i)=1 →
        let gap := F h-F l-∑ i,p i*(G (t i) h-G (t i) l)
        E≤gap ∧ (gap=E ↔ ∀ i,t i=1) := by
  intro F G l h E; have ss := ps.1; have ssq := sq_sqrt ss.le
  have rt := sqrt_pos.mpr ss; have sq := sq_sqrt (show 0≤1+s by linarith only [ss])
  have lh : l*h=1 := by dsimp only [l,h]; nlinarith only [ssq,sq]
  have ph : 0<h := by dsimp only [h]; positivity
  have pl : 0<l := pos_of_mul_pos_left (lh ▸ zero_lt_one) ph.le
  have lt : l<h := by dsimp only [l,h]; linarith only [rt]
  have shift (u v : ℝ) (pu : 0<u) (pv : 0<u+v) :
      arctan u+arctan v=π/2+arctan ((u*v-1)/(u+v)) := by
    have sub : v*(-(1/u))<1 := by
      rw [mul_neg,←div_eq_mul_one_div]; linarith only [(lt_div_iff₀ pu).mpr
        (show -1*u<v by linarith only [pv])]
    have z := arctan_add sub; rw [arctan_neg,one_div,arctan_inv_of_pos pu] at z
    have frac : (v+ -(1/u))/(1-v* -(1/u))=(u*v-1)/(u+v) := by
      apply (div_eq_div_iff (sub_pos.mpr sub).ne' pv.ne').mpr; field_simp; ring
    rw [one_div] at frac; rw [frac] at z; linarith only [z]
  let v := fun x : ℝ => (x-1/x)/2
  let Q := fun b : ℝ => arctan ((1-s)*b/(s+b^2))/2
  have delta x (px : 0<x) : F x-G 1 x=Q (v x) := by
    have p := shift ((x+a)/s) ((x-a)/s) (div_pos (add_pos px pa) ss)
      (by rw [←add_div]; exact div_pos (by linarith only [px]) ss)
    have q := shift x x px (add_pos px px)
    have f : (((x+a)/s)*((x-a)/s)-1)/((x+a)/s+(x-a)/s)=v x/s := by
      have num : ((x+a)/s)*((x-a)/s)-1=(x^2-1)/s^2 := by
        field_simp; nlinarith only [unit]
      have den : (x+a)/s+(x-a)/s=2*x/s := by ring
      rw [num,den]; dsimp only [v]; field_simp
    have g : (x*x-1)/(x+x)=v x := by dsimp only [v]; field_simp; ring
    rw [f] at p; rw [g] at q
    have z := arctan_add (show (v x/s)*(-v x)<1 by
      have e : (v x/s)*(-v x)= -(v x)^2/s := by ring
      rw [e]
      exact (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) ss.le).trans_lt
        zero_lt_one)
    rw [arctan_neg] at z
    have eq : (v x/s+ -v x)/(1-v x/s* -v x)=(1-s)*v x/(s+(v x)^2) := by
      have pos : 0<1-v x/s* -v x := by
        rw [show v x/s* -v x= -((v x)^2/s) by ring]
        linarith only [div_nonneg (sq_nonneg (v x)) ss.le]
      apply (div_eq_div_iff pos.ne' (add_pos_of_pos_of_nonneg ss (sq_nonneg _)).ne').mpr
      field_simp; ring
    rw [eq] at z; dsimp only [F,G,Q]; rw [div_one]; linarith only [p,q,z]
  let M := (1-s)/(2*sqrt s)
  have maxQ b : |Q b|≤arctan M/2 := by
    have den : 0<s+b^2 := add_pos_of_pos_of_nonneg ss (sq_nonneg _)
    have upper x : (1-s)*x/(s+x^2)≤M := by
      dsimp only [M]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_nonneg (sub_nonneg.mpr ps.2.le) (sq_nonneg (x-sqrt s)),ssq,
        congrArg (fun v => (1-s)*v) ssq]
    have a := upper b; have c := upper (-b); rw [neg_sq] at c
    dsimp only [Q]
    rw [abs_div,abs_of_pos (by norm_num : 0<(2:ℝ)),
      div_le_div_iff_of_pos_right (by norm_num),abs_le]
    constructor
    · rw [←arctan_neg,arctan_le_arctan_iff]; convert neg_le_neg c using 1; ring
    · exact arctan_le_arctan_iff.mpr a
  have hi : v h=sqrt s := by
    have inv : 1/h=l := (div_eq_iff ph.ne').mpr lh.symm
    dsimp only [v]; rw [inv]; dsimp only [l,h]; ring
  have lo : v l= -sqrt s := by
    have inv : 1/l=h := (div_eq_iff pl.ne').mpr (by simpa [mul_comm] using lh.symm)
    dsimp only [v]; rw [inv]; dsimp only [l,h]; ring
  have atH : Q (v h)=arctan M/2 := by
    rw [hi]; dsimp only [Q,M]; rw [ssq]; congr 2; field_simp; nlinarith only [ssq]
  have atL : Q (v l)= -(arctan M/2) := by
    rw [lo]; dsimp only [Q]; rw [neg_sq,mul_neg,neg_div,arctan_neg,neg_div]; rw [hi] at atH
    exact congrArg Neg.neg atH
  have val : E=arctan M := by dsimp only [E]; linarith only [delta h ph,delta l pl,atH,atL]
  refine ⟨pl,lt,lh,?_,?_⟩
  · have full x (px : 0≤x) : |F x-G 1 x|≤arctan M/2 := by
      rcases eq_or_lt_of_le px with z|p
      · subst x; dsimp only [F,G]; simp only [zero_add,zero_sub,neg_div,arctan_neg,
          add_neg_cancel,zero_div,arctan_zero,sub_zero,abs_zero]
        have mp : 0<M := div_pos (sub_pos.mpr ps.2) (by positivity)
        exact div_nonneg (arctan_nonneg.mpr mp.le) (by norm_num)
      · rw [delta x p]; exact maxQ _
    intro x px y py; rw [val]; have m := abs_le.mp (full x px); have n := abs_le.mp (full y py)
    rw [abs_le]; constructor <;> linarith only [m.1,m.2,n.1,n.2]
  · intro I _ p t pos mass gap; let B := fun z : ℝ => G z h-G z l
    have band z (pz : 0<z) : B z=arctan ((h-l)*z/(z^2+1)) := by
      have e := arctan_add (show (h/z)*(-(l/z))<1 by
        nlinarith only [mul_pos (div_pos ph pz) (div_pos pl pz)])
      rw [arctan_neg] at e; dsimp only [B,G]; rw [sub_eq_add_neg,e]; congr 1
      have den : 0<1-h/z* -(l/z) := by nlinarith only [mul_pos (div_pos ph pz) (div_pos pl pz)]
      apply (div_eq_div_iff den.ne' (by positivity : z^2+1≠0)).mpr
      field_simp; linear_combination (l-h)*lh
    have less z (pz : 0<z) (ne : z≠1) : B z<B 1 := by
      rw [band z pz,band 1 zero_lt_one,arctan_lt_arctan_iff]; norm_num
      apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr
      nlinarith only [mul_pos (sub_pos.mpr lt) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    have diff : gap-E=∑ i,p i*(B 1-B (t i)) := by
      dsimp only [gap,E,B]; simp_rw [mul_sub,sum_sub_distrib,←sum_mul,mass,one_mul]; ring
    have non i : 0≤p i*(B 1-B (t i)) := by
      by_cases h : t i=1
      · simp [h]
      · exact mul_nonneg (pos i).1.le (sub_nonneg.mpr (less _ (pos i).2 h).le)
    refine ⟨sub_nonneg.mp (diff ▸ sum_nonneg (fun i _ => non i)),?_⟩; constructor
    · intro eq i; by_contra! ne; have gt := mul_pos (pos i).1 (sub_pos.mpr (less _ (pos i).2 ne))
      have a := single_le_sum (s := univ) (fun j _ => non j) (mem_univ i)
      linarith only [gt,a,diff,eq]
    · intro all; simp_rw [all,sub_self,mul_zero,sum_const_zero] at diff; linarith only [diff]

end MathlibExt.Probability
