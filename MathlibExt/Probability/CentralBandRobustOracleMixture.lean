/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Central band for robust two-target sampling

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle mean. Here a fixed effort
allocation must serve either of two normalized stratum targets.
-/

@[expose] public section
namespace MathlibExt.Probability.CentralBandRobustOracleMixture
open Finset

/-- **Unnormalized effort for two target profiles at a chosen squared-load mixture.**
For shares $a,b$ of a single named stratum, blend their squared loads using
weight $t$ on the first target. The square root gives its effort before
normalizing across all strata. Numeric inputs outside the probability ranges
have no design interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a bounded oracle mean. Here the same
samples must serve either of two known weighted means. -/
noncomputable def root (a b t : ℝ) := Real.sqrt (t*a^2+(1-t)*b^2)

private theorem pos (a b t : ℝ) (pa : 0 < a) (pb : 0 < b) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0<root a b t := by
  apply Real.sqrt_pos.mpr; by_cases z : t=0
  · simp [z,sq_pos_of_pos pb]
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm z)) (sq_pos_of_pos pa))
      (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg b))

private theorem quarter (a b : ℝ) (pa : 0 < a) (pb : 0 < b) :
    2*(a-b)≤(a^2-b^2)/root a b (1/4) ∧ (a≠b → 2*(a-b)<(a^2-b^2)/root a b (1/4)) := by
  let s := root a b (1/4); have ps : 0<s := pos a b _ pa pb (by norm_num)
  have sq : s^2=(1/4)*a^2+(1-1/4)*b^2 := Real.sq_sqrt (by positivity)
  by_cases e : a=b
  · subst b; simp
  have factor : (a+b-2*s)*(a+b+2*s)=2*b*(a-b) := by linear_combination -4*sq
  have fpos : 0<a+b+2*s := by linarith
  have p : 0<(a-b)*(a+b-2*s) := by
    apply pos_of_mul_pos_left (b:=a+b+2*s) _ fpos.le
    rw [mul_assoc,factor]; nlinarith only [mul_pos pb (sq_pos_of_ne_zero (sub_ne_zero.mpr e))]
  have lt : 2*(a-b)<(a^2-b^2)/s := (lt_div_iff₀ ps).mpr (by linarith only [p])
  exact ⟨lt.le,fun _ ↦ lt⟩

/-- **A least-favorable squared-load mixture is central, and every interior weight occurs.**
On a finite roster let two strictly positive stratum-share profiles sum to
one and differ at a named stratum. Some mixture weight strictly between one
quarter and three quarters equalizes their variance bills. With positive unit
effort their common worst bill is attained only by normalized root efforts.
The interval is sharp: at each of its interior weights a pair of distinct,
strictly positive binary target laws has that weight as its only equalizing
mixture in the unit interval. Bills omit the common sampling-noise scale.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan samples an oracle mean. Requiring a single
effort design for either normalized target leads to the central mixture restriction proved here.
-/
theorem design {I : Type*} [Fintype I] (p q : I → ℝ) (o : I) (ne : p o ≠ q o)
    (live : ∀ i, 0 < p i ∧ 0 < q i) (unit : (∑ i, p i) = 1 ∧ (∑ i, q i) = 1) :
    (∃ t∈Set.Ioo (1/4:ℝ) (3/4),let s := fun i ↦ root (p i) (q i) t; let Z := ∑ i,s i
      let x := fun i ↦ s i/Z; let bill := fun (a z : I → ℝ) ↦ ∑ i,(a i)^2/z i
      (∀ i,0<x i) ∧ (∑ i,x i)=1 ∧ bill p x=Z^2 ∧ bill q x=Z^2 ∧
      ∀ z : I → ℝ, (∀ i,0<z i) → (∑ i,z i)=1 → (max (bill p z) (bill q z)≤Z^2 ↔ z=x)) ∧
    ∀ w∈Set.Ioo (1/4:ℝ) (3/4),∃ a b : ℝ,a∈Set.Ioo (0:ℝ) 1 ∧ b∈Set.Ioo (0:ℝ) 1 ∧ b<a ∧
      ∀ t∈Set.Icc (0:ℝ) 1, ((a^2-b^2)/root a b t+((1-a)^2-(1-b)^2)/root (1-a) (1-b) t=0 ↔ t=w) := by
  classical
  let D := fun t : ℝ ↦ ∑ i,((p i)^2-(q i)^2)/root (p i) (q i) t
  have lower (f g : I → ℝ) (h : ∀ i,0<f i ∧ 0<g i) (u : (∑ i,f i)=(∑ i,g i)) (sep : f o≠g o) :
      0<∑ i,((f i)^2-(g i)^2)/root (f i) (g i) (1/4) := by
    have lt := sum_lt_sum (s:=univ) (fun i _ ↦ (quarter _ _ (h i).1 (h i).2).1)
      ⟨o,mem_univ _,(quarter _ _ (h o).1 (h o).2).2 sep⟩
    rwa [←mul_sum,sum_sub_distrib,u,sub_self,mul_zero] at lt
  have l : 0<D (1/4) := lower p q live (unit.1.trans unit.2.symm) ne
  have r : D (3/4)<0 := by
    have e := lower q p (fun i ↦ (live i).symm) (unit.2.trans unit.1.symm) (Ne.symm ne)
    have refl i : root (p i) (q i) (3/4)=root (q i) (p i) (1/4) := by unfold root; congr 1; ring
    change (∑ i,((p i)^2-(q i)^2)/root (p i) (q i) (3/4))<0
    have sign i : (p i)^2-(q i)^2= -((q i)^2-(p i)^2) := by ring
    simp_rw [refl,sign,neg_div]; rw [sum_neg_distrib]; linarith
  have cont : ContinuousOn D (Set.Icc (1/4:ℝ) (3/4)) := by
    apply continuousOn_finsetSum; intro i _; apply continuousOn_const.div
    · unfold root; fun_prop
    · intro t ht
      exact (pos _ _ _ (live i).1 (live i).2 ⟨by linarith [ht.1],by linarith [ht.2]⟩).ne'
  obtain ⟨t,ht,z⟩ := intermediate_value_Icc' (f:=D) (by norm_num : (1/4:ℝ)≤3/4) cont ⟨r.le,l.le⟩
  have inner : t∈Set.Ioo (1/4:ℝ) (3/4) := ⟨lt_of_le_of_ne ht.1 (fun e ↦ l.ne' (e ▸
      z)),lt_of_le_of_ne ht.2 (fun e ↦ r.ne (e ▸ z))⟩
  constructor
  · refine ⟨t,inner,?_⟩; intro s Z x bill
    have tt : t∈Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have ps i : 0<s i := pos _ _ _ (live i).1 (live i).2 tt
    have sq i : (s i)^2=t*(p i)^2+(1-t)*(q i)^2 := Real.sq_sqrt (add_nonneg (mul_nonneg tt.1
        (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr tt.2) (sq_nonneg _)))
    have pZ : 0<Z := sum_pos (fun i _ ↦ ps i) ⟨o,mem_univ _⟩
    have ux : (∑ i,x i)=1 := by dsimp only [x]; rw [←sum_div,div_self pZ.ne']
    have equal : bill p x=bill q x := by
      dsimp only [D] at z; simp_rw [sub_div] at z; rw [sum_sub_distrib] at z
      have fac (f : I → ℝ) i : (f i)^2/x i=Z*((f i)^2/s i) := by dsimp only [x]; field_simp
      dsimp only [bill]; simp_rw [fac]; rw [←mul_sum,←mul_sum]; congr 1; linarith only [z]
    have mix (w : I → ℝ) : t*bill p w+(1-t)*bill q w=∑ i,(s i)^2/w i := by
      dsimp only [bill]
      rw [mul_sum,mul_sum,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [sq]
      ring
    have exactCost : bill q x=Z^2 := by
      have h := mix x; rw [equal] at h
      have each i : (s i)^2/x i=Z*s i := by dsimp [x]; field_simp [(ps i).ne',pZ.ne']
      simp_rw [each] at h; rw [←mul_sum] at h; linear_combination h
    refine ⟨fun i ↦ div_pos (ps i) pZ,ux,equal.trans exactCost,exactCost,?_⟩
    intro w pw uw; constructor
    · intro safe; obtain ⟨l,r⟩ := max_le_iff.mp safe
      have limit : (∑ i,(s i)^2/w i)≤Z^2 := by
        rw [←mix]; have a := mul_nonneg tt.1 (sub_nonneg.mpr l)
        nlinarith only [a,mul_nonneg (sub_nonneg.mpr tt.2) (sub_nonneg.mpr r)]
      have expand i : (s i-Z*w i)^2/w i=(s i)^2/w i-2*Z*s i+Z^2*w i := by
        field_simp [(pw i).ne']
        ring
      have total : (∑ i,(s i-Z*w i)^2/w i)=0 := by
        apply le_antisymm _ (sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _) (pw i).le)
        simp_rw [expand]
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,uw,mul_one]
        change _-2*Z*Z+Z^2≤0
        linarith only [limit]
      funext i
      have h := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ div_nonneg (sq_nonneg _) (pw i).le)).mp
          total i (mem_univ _)
      have e := sq_eq_zero_iff.mp ((div_eq_zero_iff.mp h).resolve_right (pw i).ne')
      apply (eq_div_iff pZ.ne').mpr; linarith only [e]
    · rintro rfl; simp [equal,exactCost]
  · intro w hw; let m := 2*w-1/2; have pm : 0<m := by dsimp [m]; linarith [hw.1]
    have lm : m<1 := by dsimp [m]; linarith [hw.2]
    let a := 2*m-m^2; let b := m^2; have mb : 0<m*(1-m) := mul_pos pm (sub_pos.mpr lm)
    have ha : a∈Set.Ioo (0:ℝ) 1 := by
      constructor <;> dsimp [a]
      · nlinarith only [pm,mb]
      · nlinarith only [sq_pos_of_pos (sub_pos.mpr lm)]
    have hb : b∈Set.Ioo (0:ℝ) 1 := ⟨sq_pos_of_pos pm,by dsimp [b]; nlinarith only [lm,mb]⟩
    refine ⟨a,b,ha,hb,by dsimp [a,b]; linarith only [mb],?_⟩
    intro t ht; let s := root a b t; let S := root (1-a) (1-b) t
    have ps : 0<s := pos _ _ _ ha.1 hb.1 ht
    have pS : 0<S := pos _ _ _ (sub_pos.mpr ha.2) (sub_pos.mpr hb.2) ht
    have h := ht.1; have k := sub_nonneg.mpr ht.2
    have sq : s^2=t*a^2+(1-t)*b^2 := Real.sq_sqrt (by positivity)
    have SQ : S^2=t*(1-a)^2+(1-t)*(1-b)^2 := Real.sq_sqrt (by positivity)
    change (_/s+_/S=0) ↔ _
    have fact : m^2*S^2-(1-m)^2*s^2=4*m^2*(1-m)^2*(w-t) := by
      rw [sq,SQ]; dsimp [a,b]; have mw : 4*w=1+2*m := by dsimp [m]; ring
      linear_combination -m^2*(1-m)^2*mw
    have ba : a^2-b^2=4*m^2*(1-m) := by dsimp [a,b]; ring
    have cd : (1-a)^2-(1-b)^2= -4*m*(1-m)^2 := by dsimp [a,b]; ring
    rw [ba,cd]; constructor
    · intro e; field_simp [ps.ne',pS.ne'] at e
      have eq : m*S=(1-m)*s := by
        apply mul_left_cancel₀ (show 4*m*(1-m)≠0 by positivity)
        linear_combination e
      have z : 4*m^2*(1-m)^2*(w-t)=0 := by rw [←fact]; linear_combination (m*S+(1-m)*s)*eq
      have := (mul_eq_zero.mp z).resolve_left (by positivity : 4*m^2*(1-m)^2≠0); linarith
    · rintro rfl; rw [sub_self,mul_zero] at fact
      have neg := mul_pos (sub_pos.mpr lm) ps
      have eq : m*S=(1-m)*s := by
        nlinarith only [fact,mul_pos pm pS,neg,sq_nonneg (m*S-(1-m)*s)]
      field_simp [ps.ne',pS.ne']; linear_combination 4*m*(1-m)*eq

end MathlibExt.Probability.CentralBandRobustOracleMixture
