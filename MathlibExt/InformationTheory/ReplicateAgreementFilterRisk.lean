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
open MeasureTheory Real

/-- **An agreement filter can make the midpoint of two repeat readings less precise.**
For two independent uniform errors on $[-1,1]$, let $d$ be half the absolute gap. In the
midpoint and gap coordinates the midpoint error ranges uniformly between $-(1-d)$ and
$1-d$, and the gap density is $2(1-d)$. Retaining the closest fraction $p\in(0,1)$ of pairs gives
conditional squared error $(2-p)/6$, larger than the unfiltered value. Retaining instead
the most separated fraction $p$ gives $p/6$. The difference between the two equally frequent
policies is exactly $(1-p)/3$; the signs of both selection effects are strict.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.20, p. 334 (independent uniform errors).
Proved here: the two conditional midpoint risks at equal acceptance probabilities.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem replicate_agreement_filter_risk (p : ℝ) (hp : p ∈ Set.Ioo 0 1) :
    let mass := fun a b : ℝ => ∫ d in a..b,2*(1-d)
    let err := fun a b : ℝ => ∫ d in a..b,∫ m in -(1-d)..1-d,m^2
    let close := 1-sqrt (1-p); let far := 1-sqrt p
    (∀ t∈Set.Icc (0:ℝ) 1,mass 0 t=p ↔ t=close) ∧
      (∀ t∈Set.Icc (0:ℝ) 1,mass t 1=p ↔ t=far) ∧
      err 0 close/p=(2-p)/6 ∧ err far 1/p=p/6 ∧
      err 0 close/p-err far 1/p=(1-p)/3 ∧ err far 1/p<err 0 1 ∧ err 0 1<err 0 close/p := by
  intro mass err close far
  have prob a b : mass a b=(1-a)^2-(1-b)^2 := by
    dsimp only [mass]; rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const,integral_id]; simp; ring
  have loss a b : err a b=((1-a)^4-(1-b)^4)/6 := by
    have slice d : (∫ m in -(1-d)..1-d,m^2)=(2:ℝ)*(1-d)^3/3 := by rw [integral_pow]; push_cast; ring
    have prim (x : ℝ) : HasDerivAt (fun u : ℝ => -((1-u)^4)/6) (2*(1-x)^3/3) x := by
      convert ((((hasDerivAt_id x).const_sub 1).pow 4).neg.div_const 6) using 1 <;>
        first | rfl | simp; ring
    dsimp only [err]; simp_rw [slice]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun x _ => prim x)
      (by apply Continuous.intervalIntegrable; fun_prop)]; ring
  have l := sq_sqrt (sub_nonneg.mpr hp.2.le); have h := sq_sqrt hp.1.le
  have l₀ := sqrt_nonneg (1-p); have h₀ := sqrt_nonneg p
  have cuts t (ht : t∈Set.Icc (0:ℝ) 1) : 0≤1-t := sub_nonneg.mpr ht.2
  have small : err 0 close/p=(2-p)/6 := by
    rw [loss]; dsimp only [close]
    rw [show 1-(1-sqrt (1-p))=sqrt (1-p) by ring,
      show sqrt (1-p)^4=(sqrt (1-p)^2)^2 by ring,l]
    field_simp [hp.1.ne']; ring
  have large : err far 1/p=p/6 := by
    rw [loss]; dsimp only [far]
    rw [show 1-(1-sqrt p)=sqrt p by ring,
      show sqrt p^4=(sqrt p^2)^2 by ring,h]; field_simp [hp.1.ne']; ring
  refine ⟨?_,?_,small,large,?_,?_,?_⟩
  · intro t ht; rw [prob]; dsimp only [close]; constructor
    · intro e; have z : (1-t)^2=sqrt (1-p)^2 := by rw [l]; nlinarith only [e]
      linarith only [(sq_eq_sq₀ (cuts t ht) l₀).mp z]
    · rintro rfl; simp; nlinarith only [l]
  · intro t ht; rw [prob]; dsimp only [far]; constructor
    · intro e; have z : (1-t)^2=sqrt p^2 := by rw [h]; nlinarith only [e]
      linarith only [(sq_eq_sq₀ (cuts t ht) h₀).mp z]
    · rintro rfl; simp; nlinarith only [h]
  · rw [small,large]; ring
  · rw [large,loss]; linarith only [hp.2]
  · rw [small,loss]; linarith only [hp.2]

end InformationTheory
