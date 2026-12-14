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

@[expose] public section
namespace MathlibExt.Probability
open Filter Finset Topology Set

private def bump (t : ℝ) (n : ℕ) := 2*t*(1-4*t^2)^n-t*(1-t^2)^n
private def change (L : List ℝ) (n : ℕ) := (L.map (fun t => bump t n)).sum

private theorem decay {L : List ℝ} (h : ∀ t ∈ L, t ∈ Ioo (0 : ℝ) (1 / 2)) :
    Tendsto (fun n : ℕ => (n:ℝ)*change L n) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop,change L n≤0) := by
  induction L with
  | nil => simp [change]
  | cons t L ih =>
    obtain ⟨tp,tu⟩ := h t (by simp); obtain ⟨lim,neg⟩ := ih (fun x hx => h x (by simp [hx]))
    let a := 1-4*t^2; let b := 1-t^2
    have aa : 0<a := by
      dsimp [a]; nlinarith only [mul_pos (sub_pos.mpr tu) (show 0<1/2+t by linarith)]
    have ab : a<b := by dsimp [a,b]; nlinarith only [sq_pos_of_pos tp]
    have bb : b<1 := by dsimp [b]; linarith only [sq_pos_of_pos tp]
    have pb := aa.trans ab
    have damp (r : ℝ) (pr : 0<r) (ur : r<1) := tendsto_pow_const_mul_const_pow_of_lt_one 1 pr.le ur
    have id n : change (t::L) n=bump t n+change L n := rfl
    constructor
    · have sum := (((tendsto_const_nhds (x:=2*t)).mul (damp a aa (ab.trans bb))).sub
        ((tendsto_const_nhds (x:=t)).mul (damp b pb bb))).add lim
      have h := sum.congr' (f₂:=fun n : ℕ => (n:ℝ)*change (t::L) n) (by
        filter_upwards with n; rw [id]; dsimp [bump,a,b]; ring)
      simpa using h
    · have small := tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg aa.le pb.le) ((div_lt_one pb).mpr ab)
      filter_upwards [neg,small.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn hs
      rw [div_pow,div_lt_iff₀ (pow_pos pb n)] at hs; rw [id]; change 2*t*a^n-t*b^n+_≤0
      nlinarith only [mul_neg_of_pos_of_neg tp (sub_neg.mpr hs),hn]

/-- **Increasing the panel size can revive middle-grade medians arbitrarily often.**
Each panel first draws one of its regimes uniformly, then receives independent grades.
At parameter $0<t<1/2$ the low and high grades have chances $(1+t)/2$ and $(1-2t)/2$;
the remainder is the middle grade. Even in each individual regime a majority favors
low. Consider enlarging an odd panel from $2n+1$ to $2n+3$. A median switch at either
grade boundary requires the old count to lie one vote from a majority. Counting the
two pivotal cases gives the signed change $J_n$ below, in middle-median probability
summed across the regimes (divide by their number for the uniform mixture). Despite
the same majority direction everywhere, for any number $m$ of rises followed by falls
and any minimum separation $g$, there is one roster of exactly $m$ regimes producing
all these alternating strict changes, at positive indices separated by more than $g$.
Each fixed roster eventually has no further rises. No negative regime weights are used.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent grade draws within each
regime. The separated exposure revivals under one common majority direction are proved here. -/
theorem middle_median_revivals (m g : ℕ) :
    let J := fun (L : List ℝ) (n : ℕ) => ((2*n+1).choose n:ℝ)/4^(n+1)*
      (L.map (fun t => 2*t*(1-4*t^2)^(n+1)-t*(1-t^2)^(n+1))).sum
    ∃ L : List ℝ,L.length=m ∧ (∀ t∈L,t∈Ioo (0:ℝ) (1/2)) ∧
      (∀ᶠ n in atTop,J L n≤0) ∧ ∃ u : ℕ → ℕ,(∀ i,g+u i<u (i+1)) ∧
        (∀ i<m,0<J L (u (2*i)) ∧ J L (u (2*i+1))<0) ∧ 0<u 0 := by
  intro J
  let f := fun L n => change L (n+1)
  have sign L n : (0<J L n ↔ 0<f L n) ∧ (J L n<0 ↔ f L n<0) ∧ (J L n≤0 ↔ f L n≤0) := by
    have p : 0<((2*n+1).choose n:ℝ)/4^(n+1) := div_pos
      (by exact_mod_cast Nat.choose_pos (show n≤2*n+1 by omega)) (by positivity)
    exact ⟨mul_pos_iff_of_pos_left p,
      ⟨fun h => lt_of_not_ge fun z => h.not_ge (mul_nonneg p.le z),
        fun h => mul_neg_of_pos_of_neg p h⟩,
      ⟨fun h => le_of_not_gt fun z => h.not_gt (mul_pos p z),
        fun h => mul_nonpos_of_nonneg_of_nonpos p.le h⟩⟩
  have build (k : ℕ) : ∃ L : List ℝ,L.length=k ∧ (∀ t∈L,t∈Ioo (0:ℝ) (1/2)) ∧
      ∃ u : ℕ → ℕ,(∀ i,g+u i<u (i+1)) ∧ (∀ i<k,0<f L (u (2*i)) ∧ f L (u (2*i+1))<0) ∧ 0<u 0 := by
    induction k with
    | zero => exact ⟨[],rfl,by simp,fun i => 1+(g+1)*i,
        by intro i; dsimp; rw [Nat.mul_add]; omega,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨L,len,valid,u,gaps,old,start⟩ := ih
      let t := fun j : ℕ => 1/((j:ℝ)+16)
      have small : Tendsto t atTop (𝓝 0) := by
        have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 15)
        simpa [t,Function.comp_def,Nat.cast_add,add_assoc,show (15:ℝ)+1=16 by norm_num] using h
      have validT j : t j∈Ioo (0:ℝ) (1/2) := by
        have p : (0:ℝ)<j+16 := by positivity
        exact ⟨div_pos (by norm_num) p,(div_lt_iff₀ p).mpr (by linarith [Nat.cast_nonneg j (α:=ℝ)])⟩
      have stable n : Tendsto (fun j => f (t j::L) n) atTop (𝓝 (f L n)) := by
        have cont : Continuous fun x => bump x (n+1)+f L n := by dsimp only [bump]; fun_prop
        simpa [f,bump,change,Function.comp_def] using (cont.tendsto 0).comp small
      have retain : ∀ᶠ j in atTop,∀ i∈range k,
          0<f (t j::L) (u (2*i)) ∧ f (t j::L) (u (2*i+1))<0 := by
        apply (range k).eventually_all.mpr; intro i hi; have b := old i (mem_range.mp hi)
        exact ((stable _).eventually_const_lt b.1).and ((stable _).eventually_lt_const b.2)
      have tail := (decay valid).1.comp (tendsto_add_atTop_nat 1)
      have tiny : ∀ᶠ j : ℕ in atTop,-(1/8:ℝ)<((j:ℝ)+1)*f L j := by
        simpa [f,Function.comp_def] using tail.eventually_const_lt (show -(1/8:ℝ)<0 by norm_num)
      obtain ⟨j,⟨past,oldOK⟩,oldTiny,jbig⟩ := (((eventually_ge_atTop (u (2*k)+g+1)).and retain).and
        (tiny.and (eventually_ge_atTop 16))).exists
      have jt := validT j; have jp : (0:ℝ)<j+16 := by positivity
      have id : t j*((j:ℝ)+16)=1 := div_mul_cancel₀ _ jp.ne'
      have j16 : (16:ℝ)≤j := by exact_mod_cast jbig
      have v : ((j:ℝ)+1)*4*(t j)^2≤1/4 := by
        have sub : (j:ℝ)+1≤j+16 := by linarith
        have b := mul_le_mul_of_nonneg_right sub (sq_nonneg (t j))
        have eighth : t j≤1/16 :=
          (div_le_div_iff_of_pos_left (by norm_num : (0:ℝ)<1) jp (by norm_num)).mpr (by linarith)
        nlinarith only [b,eighth,congrArg (fun x => x*t j) id]
      have cross := mul_nonneg (sub_nonneg.mpr jt.2.le) (show 0≤1/2+t j by linarith [jt.1])
      have low := one_add_mul_le_pow (a:=-(4*(t j)^2)) (by nlinarith only [cross]) (j+1)
      have top : (1-(t j)^2)^(j+1)≤1 := pow_le_one₀ (show 0≤1-(t j)^2 by nlinarith only [cross])
        (show 1-(t j)^2≤1 by linarith only [sq_nonneg (t j)])
      have l : 3/4≤(1-4*(t j)^2)^(j+1) := by
        push_cast at low; simpa only [sub_eq_add_neg] using
          (show 3/4≤(1+ -(4*(t j)^2))^(j+1) by linarith only [low,v])
      have large : t j/2≤bump (t j) (j+1) := by
        dsimp only [bump]; nlinarith only [mul_le_mul_of_nonneg_left l jt.1.le,
          mul_le_mul_of_nonneg_left top jt.1.le]
      have enough : 1/4≤((j:ℝ)+1)*t j := by
        nlinarith only [id,mul_nonneg (sub_nonneg.mpr j16) jt.1.le]
      have positive : 0<f (t j::L) j := by
        change 0<bump (t j) (j+1)+f L j
        by_contra! no
        nlinarith only [oldTiny,enough,
          mul_le_mul_of_nonneg_left large (show (0:ℝ)≤j+1 by positivity),
          mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ)≤j+1 by positivity) no]
      have eventuallyNeg : ∀ᶠ n in atTop,f (t j::L) n<0 := by
        have neg := (tendsto_add_atTop_nat 1).eventually (decay valid).2
        let a := 1-4*(t j)^2; let b := 1-(t j)^2
        have cross2 := mul_pos (sub_pos.mpr jt.2) (show 0<1/2+t j by linarith [jt.1])
        have a0 : 0<a := by dsimp [a]; nlinarith only [cross2]
        have ab : a<b := by dsimp [a,b]; nlinarith only [sq_pos_of_pos jt.1]
        have b0 := a0.trans ab
        have powlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg a0.le b0.le)
          ((div_lt_one b0).mpr ab)).comp (tendsto_add_atTop_nat 1)
        filter_upwards [neg,powlim.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with n hn small
        change (a/b)^(n+1)<1/2 at small; rw [div_pow,div_lt_iff₀ (pow_pos b0 _)] at small
        change 2*t j*a^(n+1)-t j*b^(n+1)+change L (n+1)<0
        nlinarith only [hn,mul_neg_of_pos_of_neg jt.1 (sub_neg.mpr small)]
      obtain ⟨v,hv,nv⟩ := (eventuallyNeg.and (eventually_ge_atTop (j+g+1))).exists
      let U := fun i => if i<2*k then u i else if i=2*k then j else v+(i-(2*k+1))*(g+1)
      have good : ∀ t'∈t j::L,t'∈Ioo (0:ℝ) (1/2) := by simpa using And.intro jt valid
      refine ⟨t j::L,by simp [len],good,U,?_,?_,?_⟩
      · intro i
        by_cases low : i+1<2*k
        · simpa [U,low,show i<2*k by omega] using gaps i
        by_cases last : i+1=2*k
        · have le := gaps i; rw [last] at le
          simp [U,last,show i<2*k by omega]; omega
        by_cases mid : i=2*k
        · subst i; simp [U]; omega
        · have shift : i+1-(2*k+1)=(i-(2*k+1))+1 := by omega
          simp only [U,show ¬i<2*k by omega,low,mid,last,ite_false,shift,Nat.add_mul,one_mul]; omega
      · intro i hi; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
        · simpa [U,show 2*i<2*k by omega,show 2*i+1<2*k by omega] using oldOK i (mem_range.mpr h)
        · simpa [U] using And.intro positive hv
      · by_cases z : k=0
        · have jj : 0<j := by omega
          simpa [U,z] using jj
        · simpa [U,show 0<2*k by omega] using start
  obtain ⟨L,len,law,u,gaps,alt,start⟩ := build m
  refine ⟨L,len,law,?_,u,gaps,
    fun i h => ⟨(sign ..).1.mpr (alt i h).1,(sign ..).2.1.mpr (alt i h).2⟩,start⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (decay law).2] with n h
  exact (sign ..).2.2.mpr h

end MathlibExt.Probability
