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
open Real Set Filter Topology

/-- **Memorylessness at two pooled ages leaves a sharp alternating finite-horizon band.**
Choose age one with probability $p$ and age two otherwise. The observed pooled
survival after each audited date is the same fraction of its survival before the
lottery. Assume that fraction is strictly smaller than $p$. For a horizon of $N$
audits the initial retention, in fixed-point odds coordinates, ranges over the
*whole* interval between two explicit endpoints. They exchange order with the parity
of $N$ and contract at an exact geometric rate. With positive audit tolerance even
infinite monitoring leaves a sharp interval: all of it is realized by period-two
retentions, with width equal to the width of the audit band divided by $p$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies the finite age lottery. The
partial-memorylessness band and its sharp rates are proved here. -/
theorem pooled_age_memoryless_band (p r : ℝ) (pp : p ∈ Ioo (0 : ℝ) 1)
    (pr : r ∈ Ioo (0 : ℝ) 1) (cap : r * (p + (1 - p) * r) < p) :
    let c := r*(p+(1-p)*r); let u := r+p/(1-p)
    let H := fun x => (x-r)/(x+u)
    let fit := fun (n : ℕ) (x : ℕ → ℝ) => (∀ i≤n,x i∈Icc (0:ℝ) 1) ∧
      ∀ i<n,x i*(p+(1-p)*x (i+1))=c
    (∀ n : ℕ,{y : ℝ | ∃ x,fit n x ∧ y=H (x 0)}=
      (fun v => (-r/u)^n*v) '' Icc (H 0) (H 1)) ∧
      (∀ n : ℕ, |(-r/u)^n*H 1-(-r/u)^n*H 0|=(r/u)^n*(H 1-H 0)) ∧
        Tendsto (fun n : ℕ => (r/u)^n*(H 1-H 0)) atTop (𝓝 0) ∧
      ∀ a b : ℝ,0<a → a<b → b≤1 →
        let L := a*(p+(1-p)*b); let U := b*(p+(1-p)*a)
        let good := fun x : ℕ → ℝ => (∀ i,x i∈Icc (0:ℝ) 1) ∧
          ∀ i,x i*(p+(1-p)*x (i+1))∈Icc L U
        (U-L=p*(b-a)) ∧ ∀ y : ℝ,(∃ x,good x ∧ x 0=y) ↔
          y∈Icc a b := by
  intro c u H fit; let T := fun x => c/(p+(1-p)*x)
  have q := sub_pos.mpr pp.2; have pc : 0<c := mul_pos pr.1 (add_pos pp.1 (mul_pos q pr.1))
  have ru : r<u := lt_add_of_pos_right _ (div_pos pp.1 q); have pu := pr.1.trans ru
  have den x (hx : 0≤x) : 0<p+(1-p)*x := add_pos_of_pos_of_nonneg pp.1 (mul_nonneg q.le hx)
  have maps x (hx : x∈Icc (0:ℝ) 1) : T x∈Icc (0:ℝ) 1 := by
    refine ⟨(div_pos pc (den _ hx.1)).le,(div_le_one (den _ hx.1)).mpr ?_⟩
    linarith only [cap,mul_nonneg q.le hx.1]
  have linear x (hx : 0≤x) : H (T x)=(-r/u)*H x := by
    have pos := div_pos pc (den _ hx)
    dsimp only [H,T]; apply (div_eq_iff (add_pos pos pu).ne').mpr
    field_simp [(den _ hx).ne',(add_pos_of_nonneg_of_pos hx pu).ne',pu.ne']
    dsimp only [u,c]; field_simp; ring
  have comp n x (f : fit n x) : H (x 0)=(-r/u)^n*H (x n) := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      have one : x 0=T (x 1) := (eq_div_iff (den _ (f.1 1 (by omega)).1).ne').mpr (f.2 0 (by omega))
      have tail : fit n (fun j => x (j+1)) :=
        ⟨fun i hi => f.1 _ (by omega),fun i hi => f.2 _ (by omega)⟩
      rw [one,linear _ (f.1 1 (by omega)).1,ih _ tail,pow_succ]; ring
  have order (x y : ℝ) (px : 0≤x) (xy : x<y) : H x<H y := by
    apply (div_lt_div_iff₀ (add_pos_of_nonneg_of_pos px pu)
      (add_pos_of_nonneg_of_pos (px.trans xy.le) pu)).mpr
    nlinarith only [mul_pos (sub_pos.mpr xy) (add_pos pr.1 pu)]
  have inc : H 0<H 1 := order 0 1 le_rfl zero_lt_one
  have rangeH : H '' Icc (0:ℝ) 1=Icc (H 0) (H 1) := by
    apply le_antisymm
    · rintro _ ⟨x,h,rfl⟩
      have mono : MonotoneOn H (Ici 0) := (show StrictMonoOn H (Ici 0) from
        fun x hx y _ lt => order x y hx lt).monotoneOn
      exact ⟨mono le_rfl h.1 h.1,mono h.1 zero_le_one h.2⟩
    · apply intermediate_value_Icc zero_le_one; apply ContinuousOn.div (by fun_prop) (by fun_prop)
      exact fun x hx => (add_pos_of_nonneg_of_pos hx.1 pu).ne'
  refine ⟨?_,?_,?_,?_⟩
  · intro n; ext y; constructor
    · rintro ⟨x,f,rfl⟩; exact ⟨H (x n),rangeH ▸ ⟨_,f.1 _ le_rfl,rfl⟩,(comp _ _ f).symm⟩
    · rintro ⟨v,hv,rfl⟩; rw [←rangeH] at hv; obtain ⟨b,hb,rfl⟩ := hv
      let x := fun i => T^[n-i] b
      have stay j : T^[j] b∈Icc (0:ℝ) 1 := by
        induction j with
        | zero => exact hb
        | succ j ih => rw [Function.iterate_succ_apply']; exact maps _ ih
      have f : fit n x := by
        refine ⟨fun i _ => stay _,?_⟩; intro i hi; dsimp only [x]
        rw [show n-i=(n-(i+1))+1 by omega,Function.iterate_succ_apply']
        exact div_mul_cancel₀ _ (den _ (stay _).1).ne'
      refine ⟨x,f,?_⟩; rw [comp n x f]; simp [x]
  · intro n; rw [←mul_sub,abs_mul,abs_pow,abs_div,abs_neg,abs_of_pos pr.1,abs_of_pos pu,
      abs_of_pos (sub_pos.mpr inc)]
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos pr.1 pu).le
      ((div_lt_one pu).mpr ru)).mul_const (H 1-H 0)
  · intro a b pa ab ub L U good; have pb := pa.trans ab
    refine ⟨by dsimp only [L,U]; ring,?_⟩; intro y; constructor
    · rintro ⟨x,g,hx⟩
      let A := sInf (Set.range x); let B := sSup (Set.range x)
      have bd : BddBelow (Set.range x) := ⟨0,by rintro _ ⟨i,rfl⟩; exact (g.1 i).1⟩
      have bu : BddAbove (Set.range x) := ⟨1,by rintro _ ⟨i,rfl⟩; exact (g.1 i).2⟩
      have lo i : A≤x i := csInf_le bd ⟨i,rfl⟩; have hi i : x i≤B := le_csSup bu ⟨i,rfl⟩
      have nz : 0≤A := le_csInf (Set.range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact (g.1 i).1)
      have nB := (g.1 0).1.trans (hi 0)
      have low : L≤A*(p+(1-p)*B) := (div_le_iff₀ (den _ nB)).mp (le_csInf (Set.range_nonempty _) (by
        rintro _ ⟨i,rfl⟩; apply (div_le_iff₀ (den _ nB)).mpr
        exact (g.2 i).1.trans (mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left (hi _) q.le) _) (g.1 i).1)))
      have high : B*(p+(1-p)*A)≤U := (le_div_iff₀ (den _ nz)).mp (csSup_le
        (Set.range_nonempty _) (by
        rintro _ ⟨i,rfl⟩; apply (le_div_iff₀ (den _ nz)).mpr
        exact (mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_left (lo _) q.le) _)
          (g.1 i).1).trans (g.2 i).2))
      have width : B-A≤b-a := (mul_le_mul_iff_right₀ pp.1).mp (by
        dsimp only [L,U] at low high; linarith only [low,high])
      have left : a≤A := by
        by_contra! lt; have less : B<b := by linarith only [lt,width]
        exact (not_lt_of_ge low) (mul_lt_mul_of_pos_right lt (den _ nB) |>.trans_le
          (mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left less.le q.le) _) pa.le))
      have right : B≤b := by
        by_contra! lt; have more : a<A := by linarith only [lt,width]
        exact (not_lt_of_ge high) ((mul_lt_mul_of_pos_right lt (den _ pa.le)).trans_le
          (mul_le_mul_of_nonneg_left (add_le_add_right
            (mul_le_mul_of_nonneg_left more.le q.le) _) nB))
      exact hx ▸ ⟨left.trans (lo 0),(hi 0).trans right⟩
    · intro inside; refine ⟨fun i => if i%2=0 then y else a*b/y,?_,by simp⟩
      have py := pa.trans_le inside.1
      have inZ : a*b/y∈Icc a b := ⟨(le_div_iff₀ py).mpr (mul_le_mul_of_nonneg_left inside.2 pa.le),
        (div_le_iff₀ py).mpr (by nlinarith only [mul_le_mul_of_nonneg_right inside.1 pb.le])⟩
      have audit z (mem : z∈Icc a b) : p*z+(1-p)*(a*b)∈Icc L U := by
        dsimp only [L,U]; constructor <;> nlinarith only [mul_le_mul_of_nonneg_left mem.1 pp.1.le,
          mul_le_mul_of_nonneg_left mem.2 pp.1.le]
      refine ⟨fun i => ?_,fun i => ?_⟩
      · dsimp only; split_ifs
        · exact ⟨py.le,inside.2.trans ub⟩
        · exact ⟨pa.le.trans inZ.1,inZ.2.trans ub⟩
      · have prod : (a*b/y)*y=a*b := div_mul_cancel₀ _ py.ne'
        by_cases ev : i%2=0
        · simp only [ite_eq_left ev,ite_eq_right (show (i+1)%2≠0 by omega)]
          convert audit _ inside using 1; linear_combination (1-p)*prod
        · simp only [ite_eq_right ev,ite_eq_left (show (i+1)%2=0 by omega)]
          convert audit _ inZ using 1; linear_combination (1-p)*prod

end MathlibExt.Probability
