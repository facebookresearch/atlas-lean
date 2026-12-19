/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Approximation.FiberOscillation
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

open Set Polynomial Real ContinuousMap

-- Jiří Lebl, Basic Analysis II, v6.3, §11.7, Exercise 11.7.6(a–c), p. 189.
-- Weierstrass applied after the positive square root gives approximation on [0,1].
example {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1, |P.eval (x^2) - f x| < ε := by
  have hs : MapsTo Real.sqrt (Icc (0 : ℝ) 1) (Icc 0 1) := fun t ht =>
    ⟨sqrt_nonneg _, by simpa using sqrt_le_sqrt ht.2⟩
  obtain ⟨P, h⟩ := exists_polynomial_near_of_continuousOn 0 1 (f ∘ Real.sqrt)
    (hf.comp continuous_sqrt.continuousOn hs) ε hε
  refine ⟨P, fun x hx => ?_⟩
  have hx' : x^2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hx.1 hx.2⟩
  simpa only [Function.comp_apply, sqrt_sq hx.1] using h _ hx'

-- On [-1,1] all square polynomials fail to separate the endpoints. In particular none
-- approximate the identity to uniform error strictly less than one.
example (P : ℝ[X]) : P.eval ((-1 : ℝ)^2) = P.eval ((1 : ℝ)^2) ∧
    ¬ ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval (x^2) - x| < 1 := by
  constructor
  · norm_num
  · intro h
    have ha := abs_lt.mp (h (-1) (by norm_num))
    have hb := abs_lt.mp (h 1 (by norm_num))
    norm_num at ha hb; linarith

-- Pointwise compatibility alone is not enough: two individually feasible singleton
-- intervals on a shared fiber can prescribe incompatible values.
example : let p : C(Bool, Unit) := ContinuousMap.const _ ()
    let f : C(Bool, ℝ) := ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩
    ¬ ∃ g : C(Unit, ℝ), ∀ b, f b ≤ g (p b) ∧ g (p b) ≤ f b := by
  intro p f h
  have hf := ((exists_between_comp_iff_fiber p (fun _ => ⟨true, rfl⟩) f f).mp h) true false rfl
  norm_num [f] at hf

-- Nonconstant bounds on the two sheets are compatible. Above each observation the
-- two intervals meet at exactly one prescribed continuous value.
example {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (v : C(Y, ℝ)) :
    let p : C(Y × Bool, Y) := ⟨Prod.fst, continuous_fst⟩
    let s : C(Bool, ℝ) := ⟨fun b => if b then 1 else 0, continuous_of_discreteTopology⟩
    let l : C(Y × Bool, ℝ) := v.comp p - s.comp ⟨Prod.snd, continuous_snd⟩
    let u : C(Y × Bool, ℝ) := l + ContinuousMap.const _ 1
    ∀ h : C(Y, ℝ), (∀ x, l x ≤ h (p x) ∧ h (p x) ≤ u x) ↔ h = v := by
  intro p s l u
  obtain ⟨g, hg⟩ := (exists_between_comp_iff_fiber p (fun y => ⟨(y, true), rfl⟩) l u).mpr
    (by rintro ⟨x,b⟩ ⟨y,c⟩ he; change x = y at he; subst y
        cases b <;> cases c <;> simp [p, l, u, s]; linarith)
  have forced (h : C(Y, ℝ)) (hh : ∀ x, l x ≤ h (p x) ∧ h (p x) ≤ u x) : h = v := by
    ext y
    have h₁ := (hh (y, false)).1; have h₂ := (hh (y, true)).2
    simp [p, l, u, s] at h₁ h₂; linarith
  intro h; refine ⟨forced h, ?_⟩
  intro e; rw [e, ← forced g hg]; exact hg

-- Only one value can be observed. The optimal constant for data -1 and 3 has error 2.
example : let p : C(Bool, Unit) := ContinuousMap.const _ ()
    let f : C(Bool, ℝ) := ⟨fun b => if b then 3 else -1, continuous_of_discreteTopology⟩
    ∃ g : C(Unit, ℝ), ‖f - g.comp p‖ = 2 ∧ ∀ h : C(Unit, ℝ), 2 ≤ ‖f - h.comp p‖ := by
  intro p f
  obtain ⟨a,b,_,hM,g,hg,hopt⟩ := exists_best_comp_half_fiber_oscillation p
    (fun _ => ⟨true,rfl⟩) f
  have hi := hM true false rfl
  have he : |f a - f b| = 4 := by
    cases a <;> cases b <;> norm_num [f] at *
  rw [he] at hg hopt; exact ⟨g, by norm_num at hg; exact hg, by norm_num at hopt; exact hopt⟩
