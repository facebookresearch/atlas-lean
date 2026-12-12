/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter Set
open scoped BigOperators Topology

/-- **Critical one-over-iteration decay of an estimated mixture proportion.**
Positive normalized empirical weights average positive component likelihood ratios
$L_i$ to one, and at least one ratio differs from one. Starting at any interior weight
$x_0$, iterate the average posterior component probability with prior weight $x_n$.
Then $x_n$ strictly decreases to zero and $nx_n\to1/\sum_i w_i(L_i-1)^2$. Thus at
this critical boundary the decay is not geometric, despite all ratios being positive.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The
critical convergence rate for a two-component likelihood-ratio responsibility update is proved
here. -/
theorem critical_mixture_weight_decay {I : Type*} [Fintype I] (w L : I → ℝ)
    (pw : ∀ i, 0 < w i) (pL : ∀ i, 0 < L i) (unit : (∑ i, w i) = 1)
    (mean : (∑ i, w i * L i) = 1) (j : I) (ne : L j ≠ 1) (x : ℝ) (px : x ∈ Set.Ioo 0 1) :
    let V := ∑ i,w i*(L i-1)^2
    let T := fun t => ∑ i,w i*(t*L i/(1+t*(L i-1)))
    let v := fun n : ℕ => T^[n] x
    StrictAnti v ∧ Tendsto v atTop (𝓝 0) ∧ Tendsto (fun n : ℕ => (n:ℝ)*v n) atTop (𝓝 (1/V)) := by
  intro V T v
  let B := fun t : ℝ => ∑ i,w i*(L i-1)^2/(1+t*(L i-1))
  let A := fun t : ℝ => ∑ i,w i*L i/(1+t*(L i-1))
  have den t (ht : t∈Icc (0:ℝ) 1) i : 0<1+t*(L i-1) := by
    rcases ht.1.eq_or_lt with rfl|lt; · simp
    nlinarith only [mul_pos lt (pL i),ht.2]
  have pos t (ht : t∈Icc (0:ℝ) 1) : 0<B t := by
    have term i : 0≤w i*(L i-1)^2/(1+t*(L i-1)) :=
      div_nonneg (mul_nonneg (pw i).le (sq_nonneg _)) (den _ ht i).le
    exact (div_pos (mul_pos (pw j) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) (den _ ht j)).trans_le
      (single_le_sum (fun i _ => term i) (mem_univ j))
  have a0 : A 0=1 := by simpa [A] using mean
  have b0 : B 0=V := by simp [B,V]
  have pv : 0<V := b0 ▸ pos 0 ⟨le_rfl,zero_le_one⟩
  have factor t : T t=t*A t := by
    dsimp only [T,A]; rw [mul_sum]; apply sum_congr rfl; intro i _; ring
  have key t (ht : t∈Icc (0:ℝ) 1) : t-T t=t^2*(1-t)*B t := by
    have cell i : w i*t-w i*(t*L i/(1+t*(L i-1)))=
        t*(1-t)*(w i*(1-L i))+t^2*(1-t)*(w i*(L i-1)^2/(1+t*(L i-1))) := by
      field_simp [(den _ ht i).ne']; ring
    have e := sum_congr (s₁ := univ) rfl (fun i _ => cell i)
    simp_rw [mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,←sum_mul,←mul_sum,unit,mean] at e
    dsimp only [T,B]; simp_rw [mul_sub t (L _) 1,mul_one]; linarith only [e]
  have step t (ht : t∈Ioo (0:ℝ) 1) : 0<T t ∧ T t<t := by
    have h : t∈Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le⟩
    refine ⟨sum_pos (fun i _ => mul_pos (pw i) (div_pos (mul_pos ht.1 (pL i)) (den _ h i)))
      ⟨j,mem_univ j⟩,?_⟩
    exact sub_pos.mp ((key _ h) ▸ mul_pos (mul_pos (sq_pos_of_pos ht.1) (sub_pos.mpr ht.2))
      (pos _ h))
  have iter n : v (n+1)=T (v n) := Function.iterate_succ_apply' ..
  have bounds n : v n∈Ioo (0:ℝ) 1 := by
    induction n with
    | zero => exact px
    | succ n ih => rw [iter]; exact ⟨(step _ ih).1,(step _ ih).2.trans ih.2⟩
  have anti : StrictAnti v := strictAnti_nat_of_succ_lt (fun n => iter n ▸ (step _ (bounds _)).2)
  let l := ⨅ n,v n
  have bounded : BddBelow (Set.range v) := ⟨0,by rintro _ ⟨n,rfl⟩; exact (bounds n).1.le⟩
  have lim : Tendsto v atTop (𝓝 l) := tendsto_atTop_ciInf anti.antitone bounded
  have l0 : 0≤l := le_ciInf (fun n => (bounds n).1.le)
  have l1 : l<1 := (ciInf_le bounded 0).trans_lt px.2
  have into : Set.MapsTo v Set.univ (Icc (0:ℝ) 1) := fun n _ => ⟨(bounds n).1.le,(bounds n).2.le⟩
  have localLim : Tendsto v atTop (𝓝[Icc 0 1] l) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim,Eventually.of_forall (fun n => into (Set.mem_univ n))⟩
  have ct : ContinuousOn T (Icc (0:ℝ) 1) := by
    apply continuousOn_finsetSum; intro i _; apply continuousOn_const.mul
    exact (by fun_prop : ContinuousOn (fun t : ℝ => t*L i) (Icc 0 1)).div (by fun_prop)
      (fun t ht => (den _ ht i).ne')
  have eql : T l=l := tendsto_nhds_unique ((ct l ⟨l0,l1.le⟩).tendsto.comp localLim)
    (((tendsto_add_atTop_iff_nat 1).mpr lim).congr (fun n => iter n))
  have zl : l=0 := by by_contra h; exact (step l ⟨l0.lt_of_ne (Ne.symm h),l1⟩).2.ne eql
  rw [zl] at lim localLim
  have ca : ContinuousOn A (Icc (0:ℝ) 1) := by
    apply continuousOn_finsetSum; intro i _
    exact continuousOn_const.div (by fun_prop)
      (fun t ht => (den _ ht i).ne')
  have cb : ContinuousOn B (Icc (0:ℝ) 1) := by
    apply continuousOn_finsetSum; intro i _
    exact continuousOn_const.div (by fun_prop)
      (fun t ht => (den _ ht i).ne')
  let D := fun n => 1/v (n+1)-1/v n
  have diff n : D n=(1-v n)*B (v n)/A (v n) := by
    have h := bounds n; have p := (step _ h).1; have f := factor (v n)
    have a : 0<A (v n) := pos_of_mul_pos_right (f ▸ p) h.1.le
    have k := key (v n) ⟨h.1.le,h.2.le⟩; dsimp only [D]; rw [iter,f]; rw [f] at k
    field_simp [a.ne',h.1.ne']; apply mul_left_cancel₀ h.1.ne'; linear_combination k
  have ld : Tendsto D atTop (𝓝 V) := by
    have t := (((tendsto_const_nhds (x := (1:ℝ))).sub lim).mul
      ((cb 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp localLim))
    have z := t.div ((ca 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp localLim) (by rw [a0]; norm_num)
    rw [funext diff]; convert z using 1
    · funext n; rfl
    · rw [sub_zero,one_mul,b0,a0,div_one]
  have sum n : (∑ i∈range n,D i)=1/v n-1/x := sum_range_sub (fun i => 1/v i) n
  have drift := ld.cesaro; simp_rw [sum] at drift
  have small : Tendsto (fun n : ℕ => (n:ℝ)⁻¹*(1/x)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const (1/x)
  have invlim : Tendsto (fun n : ℕ => (n:ℝ)⁻¹*(v n)⁻¹) atTop (𝓝 V) := by
    convert drift.add small using 1
    · funext n; ring
    · rw [add_zero]
  exact ⟨anti,lim,by simpa [one_div,mul_comm] using invlim.inv₀ pv.ne'⟩

end MathlibExt.Probability
