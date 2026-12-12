/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset Real Filter
open scoped BigOperators Topology

/-- **Fractional hitting cost gives the optimal coordinate-noise relaxation exponent.**
Let a nonempty collection of nonempty Walsh frequencies carry positive squared-coefficient
masses. Coordinate attenuation $\exp(-t a_i)$ uses a unit allocation $a$ and budget $t$.
A frequency survives with multiplier $\exp(-t\sum_{i\in S}a_i)$. The smallest possible
remaining weighted sum decays with exact exponential rate $1/H$, where $H$ is the least
sum of nonnegative coordinate weights giving every occupied frequency weight at least one.
The least and the total band mass give explicit prefactors. A minimizing finite-budget
allocation misses the limiting maximin coverage by at most the log prefactor ratio divided
by the budget.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 2.35(c,d), p. 64, describes coordinate-dependent noise. The
optimal large-budget exponent and the fractional hitting criterion are proved here. -/
theorem walsh_relaxation_budget_exponent {I : Type*} [Fintype I] (F : Finset (Finset I))
    (non : F.Nonempty) (occupied : ∀ S ∈ F, S.Nonempty) (w : Finset I → ℝ)
    (pw : ∀ S ∈ F, 0 < w S) :
    let load := fun (a : I → ℝ) (S : Finset I) => ∑ i∈S,a i
    let ok := fun (a : I → ℝ) => (∀ i,0≤a i) ∧ (∑ i,a i)=1
    let hit := fun a => (∀ i,0≤a i) ∧ ∀ S∈F,1≤load a S
    let floor := fun a => F.inf' non (load a)
    let E := fun t a => ∑ S∈F,w S*exp (-(t*load a S))
    let V := fun t => sInf {z | ∃ a,ok a ∧ z=E t a}
    let W := ∑ S∈F,w S; let m := F.inf' non w
    ∃ a,ok a ∧ let g := floor a
      0<g ∧ IsLeast {z | ∃ h,hit h ∧ z=∑ i,h i} (1/g) ∧ (∀ b,ok b → floor b≤g) ∧
      (∀ t≥0,(∃ b,ok b ∧ V t=E t b) ∧ m*exp (-(t*g))≤V t ∧ V t≤W*exp (-(t*g))) ∧
      (∀ t>0,∀ b,ok b → E t b=V t → g-floor b≤log (W/m)/t) ∧
        Tendsto (fun t => -log (V t)/t) atTop (𝓝 g) := by
  classical
  intro load ok hit floor E V W m
  obtain ⟨S,hs⟩ := non; have non : F.Nonempty := ⟨S,hs⟩; obtain ⟨i,_⟩ := occupied _ hs
  let _ : Nonempty I := ⟨i⟩
  let A := Set.Icc (0:I → ℝ) (fun _ => 1) ∩ {a | (∑ i,a i)=1}
  have mem a : a∈A ↔ ok a := by
    constructor
    · rintro ⟨v,e⟩; exact ⟨v.1,e⟩
    · rintro ⟨nn,e⟩
      exact ⟨⟨nn,fun j => (single_le_sum (s := univ) (fun k _ => nn k) (mem_univ j)).trans_eq e⟩,e⟩
  have compact : IsCompact A := isCompact_Icc.inter_right (isClosed_eq (by fun_prop)
    continuous_const)
  let u := fun _ : I => (Fintype.card I:ℝ)⁻¹
  have npos : (0:ℝ)<Fintype.card I := by exact_mod_cast Fintype.card_pos
  have um : ok u := ⟨fun _ => (inv_pos.mpr npos).le,by simp [u,Fintype.card_ne_zero]⟩
  have cf : Continuous floor := by
    exact Continuous.finset_inf'_apply non (fun s _ => (show Continuous (fun a : I → ℝ => ∑ i∈s,
      a i) by fun_prop))
  obtain ⟨a,ma,top⟩ := compact.exists_isMaxOn ⟨_,(mem _).mpr um⟩ cf.continuousOn
  refine ⟨a,(mem _).mp ma,?_⟩; intro g
  have best b (okb : ok b) : floor b≤g := top ((mem _).mpr okb)
  obtain ⟨S₀,h₀,v₀⟩ := exists_mem_eq_inf' non (load u)
  have small : 0<floor u := by
    dsimp only [floor]; rw [v₀]; exact sum_pos (fun _ _ => inv_pos.mpr npos) (occupied S₀ h₀)
  have gp := small.trans_le (best _ um)
  obtain ⟨s₀,hmem,eqm⟩ := exists_mem_eq_inf' non w
  have pm : 0<m := by change 0<F.inf' non w; rw [eqm]; exact pw _ hmem
  have pW : 0<W := sum_pos pw non
  have eh t : ∃ b,ok b ∧ V t=E t b ∧ ∀ c,ok c → E t b≤E t c := by
    have co : Continuous (E t) := by dsimp only [E,load]; fun_prop
    obtain ⟨b,mb,min⟩ := compact.exists_isMinOn ⟨_,ma⟩ co.continuousOn
    have least : IsLeast {z | ∃ c,ok c ∧ z=E t c} (E t b) := by
      refine ⟨⟨b,(mem _).mp mb,rfl⟩,?_⟩; rintro _ ⟨c,h,rfl⟩; exact min ((mem _).mpr h)
    exact ⟨b,(mem _).mp mb,least.csInf_eq,fun c h => min ((mem _).mpr h)⟩
  have lower t b : m*exp (-(t*floor b))≤E t b := by
    obtain ⟨s,hs,eq⟩ := exists_mem_eq_inf' non (load b); dsimp only [floor]; rw [eq]
    exact (mul_le_mul_of_nonneg_right (inf'_le _ hs) (exp_pos _).le).trans (single_le_sum (fun s hs
      => mul_nonneg (pw s hs).le (exp_pos (-(t*load b s))).le) hs)
  have bounds t (pt : 0≤t) : m*exp (-(t*g))≤V t ∧ V t≤W*exp (-(t*g)) := by
    obtain ⟨b,h,id,min⟩ := eh t; rw [id]; constructor
    · exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (best
        b h) pt))) pm.le).trans (lower t b)
    · apply (min a ((mem a).mp ma)).trans; dsimp only [E,W]; rw [sum_mul]; apply sum_le_sum
      intro s hs
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (inf'_le _ hs) pt))) (pw s hs).le
  refine ⟨gp,?_,best,fun t pt => ⟨⟨_,(eh t).choose_spec.1,(eh t).choose_spec.2.1⟩,bounds t pt⟩,?_,
    ?_⟩
  · let b := fun i => a i/g; have sc s : load b s=load a s/g := (sum_div ..).symm
    refine ⟨⟨b,⟨fun i => div_nonneg (((mem a).mp ma).1 i) gp.le,
      fun s hs => by
        rw [sc]; exact (le_div_iff₀ gp).mpr (by simpa using inf'_le (load a) hs)⟩,?_⟩,?_⟩
    · dsimp only [b]; rw [←sum_div,((mem a).mp ma).2]
    · rintro _ ⟨h,okh,rfl⟩; let N := ∑ i,h i
      have big : 1≤N := (okh.2 S hs).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _
        _ => okh.1 i))
      have pos := zero_lt_one.trans_le big; let c := fun i => h i/N
      have okc : ok c := ⟨fun i => div_nonneg (okh.1 i) pos.le,by dsimp only [c]; rw [←sum_div,
        div_self pos.ne']⟩
      have min : 1/N≤floor c := by
        apply le_inf'; intro s m; dsimp only [c,load]; rw [←sum_div]
        exact div_le_div_of_nonneg_right (okh.2 s m) pos.le
      have v := (div_le_iff₀ pos).mp (min.trans (best c okc))
      exact (div_le_iff₀ gp).mpr (by linarith only [v])
  · intro t pt b hb eq; have h := (lower t b).trans (eq ▸ (bounds t pt.le).2)
    have v := log_le_log (mul_pos pm (exp_pos _)) h
    rw [log_mul pm.ne' (exp_pos _).ne',log_mul pW.ne' (exp_pos _).ne',log_exp,log_exp] at v
    rw [log_div pW.ne' pm.ne']; apply (le_div_iff₀ pt).mpr; linarith only [v]
  · have lim (z : ℝ) : Tendsto (fun t : ℝ => g-z/t) atTop (𝓝 g) := by
      simpa using (tendsto_const_nhds (x := g)).sub (tendsto_const_nhds.div_atTop (tendsto_id
        : Tendsto id atTop atTop) : Tendsto (fun t : ℝ => z/t) atTop (𝓝 0))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (log W)) (lim (log m))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t pt
      have pos := (mul_pos pm (exp_pos _)).trans_le (bounds t pt.le).1
      have h := log_le_log pos (bounds t pt.le).2; rw [log_mul pW.ne' (exp_pos _).ne',log_exp] at h
      field_simp [pt]; linarith only [h]
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t pt
      have h := log_le_log (mul_pos pm (exp_pos _)) (bounds t pt.le).1
      rw [log_mul pm.ne' (exp_pos _).ne',log_exp] at h; field_simp [pt]; linarith only [h]

end BooleanCube
