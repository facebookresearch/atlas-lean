/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set
open scoped BigOperators

/-- **Alpha-optimal and reliability-optimal scalings differ for heterogeneous loadings.**
At least three standardized measurements share a unit-variance factor with loadings
$0<u_i<1$, not all equal, and uncorrelated private errors of variance $1-u_i^2$. Alpha divides the
summed item variance by the composite variance, subtracts from one and multiplies
by $N/(N-1)$. There is a unique $k>0$ with $\sum_i u_i^2/(k+u_i^2)=1$. The optimal
alpha among all nonzero signed scalings is $Nk/((N-1)(1+k))$. Its directions are
proportional to $u_i/(k+u_i^2)$, whereas true-score reliability is maximized by
$u_i/(1-u_i^2)$. No nonzero weight vector can maximize both criteria.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.17, p. 37, asks about centered moments and squared
differences of independent copies. The optimal rescaling for coefficient alpha in a one-factor
measurement model with unequal loadings and its comparison with optimal true-score reliability
is proved here. -/
theorem congeneric_alpha_optimum (n : ℕ) (u : Fin (n + 3) → ℝ) (hu : ∀ i, u i ∈ Set.Ioo 0 1)
    (hetero : ∃ i j, u i ≠ u j) :
    let N : ℝ := n+3; let A := fun y : Fin (n+3) → ℝ => ∑ i,(y i)^2
    let m := fun y : Fin (n+3) → ℝ => ∑ i,u i*y i
    let W := fun y : Fin (n+3) → ℝ => ∑ i,(1-u i^2)*y i^2
    let V := fun y => W y+(m y)^2
    let alpha := fun y => N/(N-1)*(1-A y/V y); let rel := fun y => (m y)^2/V y
    let best := fun (F : (Fin (n+3) → ℝ) → ℝ) y => y≠0 ∧ ∀ z,z≠0 → F z≤F y
    let sec := fun k : ℝ => ∑ i,u i^2/(k+u i^2)
    let z := fun k (i : Fin (n+3)) => u i/(k+u i^2); let b := fun i => u i/(1-u i^2)
    ∃ k>0,sec k=1 ∧ (∀ t>0,sec t=1 ↔ t=k) ∧
      (∀ y,best alpha y ↔ ∃ c : ℝ,c≠0 ∧ ∀ i,y i=c*z k i) ∧ alpha (z k)=N*k/((N-1)*(1+k)) ∧
      (∀ y,best rel y ↔ ∃ c : ℝ,c≠0 ∧ ∀ i,y i=c*b i) ∧
      (¬∃ y,best alpha y ∧ best rel y) := by
  classical
  intro N A m W V alpha rel best sec z b
  have pN : 1<N := by dsimp only [N]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  have pos i := (hu i).1
  have err i : 0<1-u i^2 := by
    have v := (sq_lt_sq₀ (pos i).le zero_le_one).mpr (hu i).2
    linarith only [v]
  have mono : StrictAntiOn sec (Ici 0) := by
    intro x hx y hy xy; apply sum_lt_sum_of_nonempty univ_nonempty; intro i _
    exact div_lt_div_of_pos_left (sq_pos_of_pos (pos i)) (add_pos_of_nonneg_of_pos hx
      (sq_pos_of_pos (pos i))) (by linarith only [xy])
  have zero : sec 0=N := by dsimp only [sec]; simp [div_self (sq_pos_of_pos (pos _)).ne',N]
  have cap : sec N≤1 := by
    have nn : 0<N := zero_lt_one.trans pN
    have term i : u i^2/(N+u i^2)≤1/N := by
      apply (div_le_div_iff₀ (add_pos_of_pos_of_nonneg nn (sq_nonneg _)) nn).mpr
      nlinarith only [mul_pos (err i) nn,sq_nonneg (u i)]
    have v := sum_le_sum (s := univ) (fun i _ => term i)
    dsimp only [sec]; apply v.trans; simp [N]; field_simp; norm_num
  have cont : ContinuousOn sec (Icc 0 N) := by
    apply continuousOn_finsetSum; intro i _; apply continuousOn_const.div (by fun_prop)
    intro x hx; exact (add_pos_of_nonneg_of_pos hx.1 (sq_pos_of_pos (pos i))).ne'
  obtain ⟨k,hk,one⟩ := intermediate_value_Icc' (by linarith : 0≤N) cont ⟨cap,
    by rw [zero]; exact pN.le⟩
  have pk : 0<k := hk.1.lt_of_ne (by rintro rfl; linarith only [pN,one,zero])
  have d i : 0<k+u i^2 := add_pos pk (sq_pos_of_pos (pos i))
  have nonzero (a : Fin (n+3) → ℝ) (pa : ∀ i,0<a i) : a≠0 := by
    intro h; exact (pa 0).ne' (congrFun h 0)
  have vpos y (ny : y≠0) : 0<W y := by
    obtain ⟨i,ne⟩ := Function.ne_iff.mp ny
    exact (mul_pos (err i) (sq_pos_of_ne_zero ne)).trans_le (single_le_sum
      (fun j _ => mul_nonneg (err j).le (sq_nonneg (y j))) (mem_univ i))
  have total y (ny : y≠0) : 0<V y := add_pos_of_pos_of_nonneg (vpos y ny) (sq_nonneg _)
  have CS (a : Fin (n+3) → ℝ) (pa : ∀ i,0<a i) y :
      let B := ∑ i,u i^2/a i; let C := ∑ i,a i*y i^2
      (m y)^2≤B*C ∧ ((m y)^2=B*C ↔ ∃ t : ℝ,∀ i,y i=t*(u i/a i)) := by
    intro B C
    have pb : 0<B := sum_pos (fun i _ => div_pos (sq_pos_of_pos (pos i)) (pa i)) univ_nonempty
    let t := m y/B; have bt : B*t=m y := by dsimp only [t]; field_simp
    have sq i : a i*(y i-t*(u i/a i))^2=a i*y i^2-2*t*(u i*y i)+t^2*(u i^2/a i) := by
      field_simp [(pa i).ne']; ring
    have nn i := mul_nonneg (pa i).le (sq_nonneg (y i-t*(u i/a i)))
    have gap : (∑ i,a i*(y i-t*(u i/a i))^2)*B=B*C-(m y)^2 := by
      simp_rw [sq,sum_add_distrib,sum_sub_distrib,←mul_sum]; change (C-2*t*m y+t^2*B)*B=_
      rw [←bt]; ring
    refine ⟨sub_nonneg.mp (gap ▸ mul_nonneg (sum_nonneg (fun i _ => nn i)) pb.le),⟨?_,?_⟩⟩
    · intro tie; rw [←tie,sub_self] at gap; refine ⟨t,fun i => ?_⟩
      have v := (sum_eq_zero_iff_of_nonneg
        (fun i _ => nn i)).mp ((mul_eq_zero.mp gap).resolve_right pb.ne') i (mem_univ i)
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : 2≠0)).mp
        ((mul_eq_zero.mp v).resolve_left (pa i).ne'))
    · rintro ⟨c,h⟩; have cell i : u i*y i=c*(u i^2/a i) := by rw [h]; ring
      have cell' i : a i*y i^2=c^2*(u i^2/a i) := by rw [h]; field_simp [(pa i).ne']
      dsimp only [C,m,B]; simp_rw [cell,cell',←mul_sum]; ring
  have direction (y v : Fin (n+3) → ℝ) (ny : y≠0) (fit : ∃ c : ℝ,∀ i,y i=c*v i) :
      ∃ c : ℝ,c≠0 ∧ ∀ i,y i=c*v i := by
    obtain ⟨c,h⟩ := fit; refine ⟨c,?_,h⟩; rintro rfl; apply ny; funext i; simp [h i]
  have nz (v : Fin (n+3) → ℝ) (pp : ∀ i,0<v i) (y : Fin (n+3) → ℝ) (c : ℝ) (pc : c≠0)
      (e : ∀ i,y i=c*v i) : y≠0 := by
        intro h; exact (mul_ne_zero pc (pp 0).ne') ((e 0).symm.trans (congrFun h 0))
  let top := N*k/((N-1)*(1+k)); let Q := ∑ i,u i^2/(1-u i^2)
  have pq : 0<Q := sum_pos (fun i _ => div_pos (sq_pos_of_pos (pos i)) (err i)) univ_nonempty
  have ac y (ny : y≠0) : alpha y≤top ∧ (alpha y=top ↔ ∃ c : ℝ,∀ i,y i=c*z k i) := by
    have c := CS (fun i => k+u i^2) d y; change _≤sec k*_ ∧ (_=sec k*_ ↔ _) at c
    rw [one,one_mul] at c
    have sum : (∑ i,(k+u i^2)*y i^2)=(1+k)*A y-W y := by
      dsimp only [A,W]; rw [mul_sum,←sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
    rw [sum] at c; dsimp only [alpha,top]; have ptot := total y ny
    have diff : N*k/((N-1)*(1+k))-N/(N-1)*(1-A y/V y)=
        N*(((1+k)*A y-W y)-(m y)^2)/((N-1)*(1+k)*V y) := by
      field_simp [(sub_pos.mpr pN).ne',show 1+k≠0 by positivity,ptot.ne']; dsimp only [V]; ring
    have pf : 0<(N-1)*(1+k)*V y := mul_pos (mul_pos (sub_pos.mpr pN) (by positivity)) ptot
    refine ⟨sub_nonneg.mp (diff ▸ div_nonneg (mul_nonneg (by linarith)
      (sub_nonneg.mpr c.1)) pf.le),?_⟩
    rw [eq_comm,←sub_eq_zero,diff,div_eq_zero_iff,or_iff_left pf.ne',mul_eq_zero,or_iff_right
      (by linarith : N≠0),sub_eq_zero,eq_comm]; exact c.2
  have rc y (ny : y≠0) : rel y≤Q/(1+Q) ∧ (rel y=Q/(1+Q) ↔ ∃ c : ℝ,∀ i,y i=c*b i) := by
    have c := CS _ err y; dsimp only [rel]; have p := total y ny; have h := c.1
    change (m y)^2≤Q*W y at h
    rw [div_le_div_iff₀ p (by positivity),div_eq_div_iff p.ne' (by positivity)]; dsimp only [V]
    refine ⟨by linarith only [h],?_⟩; rw [←c.2]; change (_ ↔ (m y)^2=Q*W y)
    constructor <;> intro e <;> linarith only [e]
  have characterize (F : (Fin (n+3) → ℝ) → ℝ) (v : Fin (n+3) → ℝ) (pv : ∀ i,0<v i) t
      (h : ∀ y,y≠0 → F y≤t ∧ (F y=t ↔ ∃ c : ℝ,∀ i,y i=c*v i)) :
      (∀ y,best F y ↔ ∃ c : ℝ,c≠0 ∧ ∀ i,y i=c*v i) ∧ F v=t := by
    have nv := nonzero v pv; have val := (h _ nv).2.mpr ⟨1,by simp⟩
    refine ⟨fun y => ⟨fun byst => ?_,fun ⟨c,pc,hit⟩ => ?_⟩,val⟩
    · exact direction y v byst.1 ((h _ byst.1).2.mp (le_antisymm (h _ byst.1).1
        (val ▸ byst.2 v nv)))
    · have n := nz v pv y c pc hit; refine ⟨n,fun a na => ?_⟩; rw [(h _ n).2.mpr ⟨c,hit⟩]
      exact (h a na).1
  obtain ⟨aa,aval⟩ := characterize alpha (z k) (fun i => div_pos (pos i) (d i)) top ac
  obtain ⟨rr,_⟩ := characterize rel b (fun i => div_pos (pos i) (err i)) (Q/(1+Q)) rc
  refine ⟨k,pk,one,fun t pt => ⟨fun e => mono.injOn pt.le pk.le (e.trans one.symm),
    fun e => e ▸ one⟩,aa,aval,rr,?_⟩
  · rintro ⟨y,h,g⟩; obtain ⟨c,pc,cy⟩ := (aa y).mp h; obtain ⟨e,pe,ey⟩ := (rr y).mp g
    have ratio i : c*(1-u i^2)=e*(k+u i^2) := by
      have v := (cy i).symm.trans (ey i); dsimp only [z,b] at v
      field_simp [(d i).ne',(err i).ne'] at v; apply mul_right_cancel₀ (pos i).ne'
      linarith only [v]
    have nz : c+e≠0 := by
      intro h; have eq := ratio 0; have v : e= -c := by linarith only [h]
      rw [v] at eq; exact (mul_ne_zero pc (show 1+k≠0 by positivity)) (by linear_combination eq)
    obtain ⟨i,j,different⟩ := hetero; apply different
    apply (sq_eq_sq₀ (pos i).le (pos j).le).mp; apply mul_left_cancel₀ nz
    linarith only [ratio i,ratio j]

end MathlibExt.Probability
