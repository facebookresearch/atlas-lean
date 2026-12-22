/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators
universe u

private def deg {E I : Type*} [DecidableEq I] (s : Finset E) (f : E → I) (i : I) :=
  (s.filter (fun e => f e=i)).card

private def energy {E I : Type*} [Fintype I] [DecidableEq I] (s : Finset E) (f : E → I) : ℤ :=
  ∑ i,(deg s f i:ℤ)^2

private lemma balancedMin {E I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (s t : Finset E) (f : E → I) (size : s.card = t.card)
    (bal : ∀ i j, deg s f i ≤ deg s f j + 1) : energy s f≤energy t f := by
  classical
  obtain ⟨j,_,low⟩ := exists_min_image univ (deg s f) univ_nonempty
  let k : ℤ := deg s f j
  have total (v : Finset E) : (∑ i,(deg v f i:ℤ))=v.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise (s := v) (f := f) (fun _ _ => mem_univ _)).symm
  have floor (z : ℤ) : (2*k+1)*z-k*(k+1)≤z^2 := by
    rcases le_or_gt z k with h|h
    · nlinarith only [mul_nonneg_of_nonpos_of_nonpos (show z-k≤0 by omega) (show z-k-1≤0 by omega)]
    · nlinarith only [mul_nonneg (show 0≤z-k by omega) (show 0≤z-k-1 by omega)]
  have eq i : (deg s f i:ℤ)^2=(2*k+1)*(deg s f i:ℤ)-k*(k+1) := by
    have a := low i (mem_univ _); have b := bal i j; dsimp only [k]
    rcases (show deg s f i=deg s f j ∨ deg s f i=deg s f j+1 by omega) with h|h <;>
      rw [h] <;> push_cast <;> ring
  have lb := sum_le_sum (s := univ) fun i _ => floor (deg t f i)
  dsimp only [energy]; simp_rw [eq,sum_sub_distrib,←mul_sum,total,size]
  simpa only [sum_sub_distrib,←mul_sum,total] using lb

private lemma improve {E : Type*} {I J : Type u} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (s : Finset E) (f : E → I) (g : E → J) (pair : I → J → E)
    (key : ∀ e, pair (f e) (g e) = e) (rows : ∀ i j, f (pair i j) = i)
    (cols : ∀ i j, g (pair i j) = j)
    (a b : I) (gap : deg s f b + 1 < deg s f a) :
    ∃ t : Finset E,t.card=s.card ∧ energy t f<energy s f ∧ energy t g=energy s g := by
  classical
  let A := s.filter (fun e => f e=a); let B := s.filter (fun e => f e=b)
  obtain ⟨x,hx,out⟩ : ∃ x∈A,pair b (g x)∉s := by
    by_contra! all
    have le : A.card≤B.card := card_le_card_of_injOn (fun x => pair b (g x))
      (fun x hx => mem_filter.mpr ⟨all x hx,rows ..⟩) (by
        intro x hx y hy eq; have z := congrArg g eq; simp only [cols] at z
        rw [←key x,←key y,(mem_filter.mp hx).2,(mem_filter.mp hy).2,z])
    change deg s f a≤deg s f b at le; omega
  let y := pair b (g x); let t := insert y (s.erase x)
  have xs := (mem_filter.mp hx).1; have row := (mem_filter.mp hx).2
  have yos : y∉s.erase x := fun h => out (mem_of_mem_erase h)
  refine ⟨t,?_,?_,?_⟩
  · dsimp only [t]; rw [card_insert_of_notMem yos,card_erase_of_mem xs]
    have := card_pos.mpr ⟨x,xs⟩; omega
  all_goals
    have changeDeg {K : Type u} [DecidableEq K] (h : E → K) (i : K) :
        (deg t h i:ℤ)=(deg s h i:ℤ)+(if h y=i then 1 else 0)-(if h x=i then 1 else 0) := by
      have count (v : Finset E) : (deg v h i:ℤ)=∑ e∈v,if h e=i then (1:ℤ) else 0 := by simp [deg]
      have e := sum_erase_add s (fun e => if h e=i then (1:ℤ) else 0) xs
      rw [count,count,sum_insert yos]; linarith only [e]
  · have ne : a≠b := by rintro rfl; omega
    have each i : (deg t f i:ℤ)^2=(deg s f i:ℤ)^2+
          (if b=i then 2*(deg s f b:ℤ)+1 else 0)+(if a=i then 1-2*(deg s f a:ℤ) else 0) := by
      rw [changeDeg f i]; dsimp only [y]; rw [rows,row]
      by_cases bi : b=i <;> by_cases ai : a=i <;> simp_all <;> ring
    dsimp only [energy]; simp_rw [each,sum_add_distrib]; simp only [sum_ite_eq,mem_univ,ite_true]
    omega
  · dsimp only [energy]; apply sum_congr rfl; intro i _
    rw [changeDeg g i,show g y=g x from cols ..]; ring

/-- **Using distinct cross-panel pairs is most accurate when degrees balance on both sides.**
Estimate the product of two means by averaging products over a nonempty set of distinct
index pairs. Draw the two finite panels independently. Within each panel the readings are
uncorrelated with a common mean and common variance. After multiplying the mean-square
error by the square of the pair count, its three terms are the row-degree squares times
$v_X\mu_Y^2$, the column-degree squares times $v_Y\mu_X^2$, and the pair count times
$v_Xv_Y$. For positive variances and nonzero means, an optimal schedule of the same size
exists; its two degree sequences each differ by at most one, and this characterizes all
optimal schedules, including full and one-edge designs.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.20, p. 37, asks for a variance identity involving squared
linear cube scores. The degree-balance design rule for two independent panels is proved here. -/
theorem cross_panel_pair_design {I J : Type u} {Ω Ψ : Type*} [Fintype I] [Fintype J] [Nonempty I]
    [Nonempty J] [DecidableEq I] [DecidableEq J] [Fintype Ω] [Fintype Ψ]
    (P : Ω → ℝ) (Q : Ψ → ℝ) (p₀ : ∀ x, 0 ≤ P x) (q₀ : ∀ y, 0 ≤ Q y)
    (p₁ : ∑ x, P x = 1) (q₁ : ∑ y, Q y = 1) (X : I → Ω → ℝ) (Y : J → Ψ → ℝ)
    (μ ν v w : ℝ) (pm : μ ≠ 0) (pn : ν ≠ 0) (pv : 0 < v) (pw : 0 < w)
    (mx : ∀ i, (∑ x, P x * X i x) = μ) (my : ∀ j, (∑ y, Q y * Y j y) = ν)
    (xx : ∀ i j, (∑ x, P x * (X i x * X j x)) = μ ^ 2 + (if i = j then v else 0))
    (yy : ∀ i j, (∑ y, Q y * (Y i y * Y j y)) = ν ^ 2 + (if i = j then w else 0))
    (initial : Finset (I × J)) (non : initial.Nonempty) :
    let risk := fun (s : Finset (I × J)) => ∑ x,P x*(∑ y,Q y*
      (((∑ e∈s,X e.1 x*Y e.2 y)/(s.card:ℝ))-μ*ν)^2)
    let d := fun {K : Type u} [DecidableEq K] (s : Finset (I × J)) (f : I × J → K) i =>
      (s.filter fun e => f e=i).card
    let val := fun s => v*ν^2*(∑ i,(d s Prod.fst i:ℝ)^2)+w*μ^2*(∑ j,(d s Prod.snd j:ℝ)^2)+s.card*v*w
    let opt := fun s => s.card=initial.card ∧ ∀ t : Finset (I × J),t.card=s.card → risk s≤risk t
    (∀ s,0≤risk s) ∧ (∀ s,s.Nonempty → risk s*(s.card:ℝ)^2=val s) ∧
      (∃ s,opt s) ∧ ∀ s,s.card=initial.card →
      (opt s ↔ (∀ i j,d s Prod.fst i≤d s Prod.fst j+1) ∧
        (∀ i j,d s Prod.snd i≤d s Prod.snd j+1)) := by
  classical
  intro risk d val opt
  have formula (s : Finset (I × J)) (ns : s.Nonempty) : risk s*(s.card:ℝ)^2=val s := by
    let E := fun (f : Ω → Ψ → ℝ) => ∑ x,P x*(∑ y,Q y*f x y)
    let Z := fun (e : I × J) x y => X e.1 x*Y e.2 y-μ*ν
    have factor (a : Ω → ℝ) (b : Ψ → ℝ) : E (fun x y => a x*b y)=(∑ x,P x*a x)*(∑ y,Q y*b y) := by
      dsimp only [E]; simp_rw [mul_left_comm (Q _) (a _),←mul_sum,←mul_assoc,←sum_mul]
    have sub f g : E (fun x y => f x y-g x y)=E f-E g := by
      dsimp only [E]; simp only [mul_sub,sum_sub_distrib]
    have add f g : E (fun x y => f x y+g x y)=E f+E g := by
      dsimp only [E]; simp only [mul_add,sum_add_distrib]
    have scale a f : E (fun x y => a*f x y)=a*E f := by
      dsimp only [E]; simp_rw [mul_left_comm (Q _) a,←mul_sum,mul_left_comm (P _) a,←mul_sum]
    have mean (e : I × J) : E (fun x y => X e.1 x*Y e.2 y)=μ*ν := by rw [factor,mx,my]
    have one : E (fun _ _ => 1)=1 := by dsimp only [E]; simp only [mul_one,q₁,p₁]
    have cov (e h : I × J) : E (fun x y => Z e x y*Z h x y)=
        (if e.1=h.1 then v*ν^2 else 0)+(if e.2=h.2 then w*μ^2 else 0)+(if e=h then v*w else 0) := by
      have pt x y : Z e x y*Z h x y=(X e.1 x*X h.1 x)*(Y e.2 y*Y h.2 y)-
          μ*ν*(X e.1 x*Y e.2 y)-μ*ν*(X h.1 x*Y h.2 y)+(μ*ν)^2*1 := by dsimp only [Z]; ring
      simp_rw [pt]; rw [add,sub,sub,factor,scale,scale,scale,mean,mean,one,xx,yy]
      by_cases a : e.1=h.1 <;> by_cases b : e.2=h.2 <;> simp [Prod.ext_iff,a,b] <;> ring
    have sums {K : Type u} (t : Finset K) (f : K → Ω → Ψ → ℝ) :
        E (fun x y => ∑ i∈t,f i x y)=∑ i∈t,E (f i) := by
      induction t using cons_induction with
      | empty => simp [E]
      | cons i t hi ih => simp_rw [sum_cons,add,ih]
    have count {K : Type u} [Fintype K] [DecidableEq K] (f : I × J → K) (a : ℝ) :
        (∑ e∈s,∑ h∈s,if f e=f h then a else 0)=a*(∑ i,(d s f i:ℝ)^2) := by
      have eq e : (∑ h∈s,if f e=f h then a else 0)=(d s f (f e):ℝ)*a := by
        dsimp only [d]
        simp only [show ∀ h,f e=f h ↔ f h=f e from fun _ => eq_comm,
          ←sum_filter,sum_const,nsmul_eq_mul]
      simp_rw [eq,←sum_mul]
      rw [←sum_fiberwise_of_maps_to' (fun e (_ : e∈s) => mem_univ (f e))
        (fun i => (d s f i:ℝ))]
      simp only [sum_const,nsmul_eq_mul]; dsimp only [d]; simp_rw [←sq]; ring
    have nz : (s.card:ℝ)≠0 := by exact_mod_cast ns.card_pos.ne'
    have pt x y : (((∑ e∈s,X e.1 x*Y e.2 y)/(s.card:ℝ))-μ*ν)^2*(s.card:ℝ)^2=
        ∑ e∈s,∑ h∈s,Z e x y*Z h x y := by
      simp_rw [←mul_sum,←sum_mul]; dsimp only [Z]; rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
      field_simp
    change E _*(s.card:ℝ)^2=val s; rw [mul_comm,←scale]
    simp_rw [mul_comm ((s.card:ℝ)^2),pt,sums,cov,sum_add_distrib]
    rw [count,count]; simp [val,mul_comm,mul_assoc]; ring
  refine ⟨fun s => sum_nonneg (fun x _ => mul_nonneg (p₀ x)
      (sum_nonneg (fun y _ => mul_nonneg (q₀ y) (sq_nonneg _)))),formula,?_,?_⟩
  · obtain ⟨s,hs,min⟩ := exists_min_image
      (univ.filter (fun s : Finset (I × J) => s.card=initial.card)) risk
      ⟨initial,by simp⟩
    exact ⟨s,(mem_filter.mp hs).2,fun t h => min t (by simp [h,(mem_filter.mp hs).2])⟩
  · intro s hs; have ns : s.Nonempty := card_pos.mp (hs ▸ non.card_pos)
    have scale (t : Finset (I × J)) (sz : t.card=s.card) : risk s≤risk t ↔ val s≤val t := by
      rw [←formula s ns,←formula t (card_pos.mp (sz ▸ ns.card_pos)),sz]
      exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (Nat.cast_pos.mpr ns.card_pos))).symm
    have express t : val t=v*ν^2*(energy t Prod.fst:ℝ)+w*μ^2*(energy t Prod.snd:ℝ)+t.card*v*w := by
      simp [val,energy,d,deg]
    constructor
    · intro best; by_contra! bad
      have step {f₁ f₂ : Finset (I × J) → ℤ} {t : Finset (I × J)} (sz : t.card=s.card)
          (z : v*ν^2*(f₁ s:ℝ)+w*μ^2*(f₂ s:ℝ)+s.card*v*w≤v*ν^2*(f₁ t:ℝ)+w*μ^2*(f₂ t:ℝ)+t.card*v*w)
          (drop : f₁ t<f₁ s ∧ f₂ t=f₂ s ∨ f₁ t=f₁ s ∧ f₂ t<f₂ s) : False := by
        rcases drop with ⟨l,e⟩|⟨e,l⟩ <;> rw [sz,e] at z
        · nlinarith only [z,mul_pos (mul_pos pv (sq_pos_of_ne_zero pn))
            (sub_pos.mpr (show (f₁ t:ℝ)<f₁ s by exact_mod_cast l))]
        · nlinarith only [z,mul_pos (mul_pos pw (sq_pos_of_ne_zero pm))
            (sub_pos.mpr (show (f₂ t:ℝ)<f₂ s by exact_mod_cast l))]
      by_cases rows : ∀ i j,d s Prod.fst i≤d s Prod.fst j+1
      · have cols := bad rows; obtain ⟨i,j,l⟩ := cols
        obtain ⟨t,sz,lt,eq⟩ := improve s Prod.snd Prod.fst (fun a b => (b,a))
          (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) i j l
        exact step (f₁ := fun U => energy U Prod.fst) (f₂ := fun U => energy U Prod.snd) sz
          (by simpa only [express] using (scale t sz).mp (best.2 t sz)) (Or.inr ⟨eq,lt⟩)
      · push Not at rows; obtain ⟨i,j,l⟩ := rows
        obtain ⟨t,sz,lt,eq⟩ := improve s Prod.fst Prod.snd Prod.mk
          (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) i j l
        exact step (f₁ := fun U => energy U Prod.fst) (f₂ := fun U => energy U Prod.snd) sz
          (by simpa only [express] using (scale t sz).mp (best.2 t sz)) (Or.inl ⟨lt,eq⟩)
    · rintro ⟨a,b⟩; refine ⟨hs,fun t sz => (scale t sz).mpr ?_⟩
      rw [express,express,sz]; gcongr
      · exact_mod_cast balancedMin s t Prod.fst sz.symm a
      · exact_mod_cast balancedMin s t Prod.snd sz.symm b

end MathlibExt.Probability
