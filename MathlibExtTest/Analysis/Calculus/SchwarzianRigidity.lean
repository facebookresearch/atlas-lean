/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.SchwarzianRigidity
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Set Real

-- Jiří Lebl, Basic Analysis I, v6.3, §4.2, Exercise 4.2.8, p. 169: equality of the first
-- derivatives on an open interval forces the functions to differ there by a constant.
example {a b : ℝ} {f g : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Ioo a b))
    (hg : DifferentiableOn ℝ g (Ioo a b)) (h : EqOn (deriv f) (deriv g) (Ioo a b)) :
    ∃ C : ℝ, ∀ x ∈ Ioo a b, f x = g x + C := by
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (f - g) 0 x := by
    have hm := isOpen_Ioo.mem_nhds hx
    simpa [h hx] using ((hf.differentiableAt hm).hasDerivAt.sub (hg.differentiableAt hm).hasDerivAt)
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo (hf.sub hg)
    (fun x hx => (hd x hx).deriv)
  exact ⟨C, fun x hx => by have hh := hC x hx; simp only [Pi.sub_apply] at hh; linarith⟩

local notation:max "𝒮" f:max => (fun x : ℝ => deriv (deriv (deriv f)) x / deriv f x -
  (3 / 2) * (deriv (deriv f) x / deriv f x) ^ 2)

-- S(g)=0 on the entire line: normalizing at two points now forces the identity.
example {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) (hp : ∀ x, 0 < deriv g x)
    (hs : ∀ x, (𝒮 g) x = 0) (h₀ : g 0 = 0) (h₁ : g 1 = 1) : g = id := by
  have he : EqOn (𝒮 (id : ℝ → ℝ)) (𝒮 g) univ := fun x _ => by simpa using (hs x).symm
  obtain ⟨u, v, _, h⟩ := exists_affine_of_schwarzian_eq_of_surjOn isOpen_univ isPreconnected_univ
    contDiff_id.contDiffOn hg.contDiffOn (fun x _ => by simp) (fun x _ => hp x) he
    (fun x _ => ⟨x, mem_univ _, rfl⟩)
  have hv := h 0 (mem_univ _); simp [h₀] at hv
  have hu := h 1 (mem_univ _); simp [h₁, ← hv] at hu
  funext x; simpa [← hv, ← hu] using h x (mem_univ _)

-- The onto hypothesis really matters: exp(x) and -exp(-x) have positive derivatives and
-- identical Schwarzian, but are related by -1/t rather than by an affine change.
example : let f := Real.exp; let g := fun x : ℝ => -exp (-x)
    (∃ A B C D : ℝ, A * D - B * C = 1 ∧ ∀ x : ℝ,
      0 < C * f x + D ∧ g x = (A * f x + B) / (C * f x + D)) ∧
    ¬ ∃ u v : ℝ, ∀ x : ℝ, g x = u * f x + v := by
  intro f g
  have hdf : deriv f = f := Real.deriv_exp
  have hdt : deriv (fun x : ℝ => exp (-x)) = g := by
    funext x; exact ((hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg).deriv.trans (by simp [g])
  have hdg : deriv g = fun x : ℝ => exp (-x) := by
    funext x; exact ((hasDerivAt_exp (-x)).comp x (hasDerivAt_id' x).neg).neg.deriv.trans (by simp)
  have he : EqOn (𝒮 f) (𝒮 g) univ := by
    intro x _; dsimp only; rw [hdf, hdf, hdf, hdg, hdt, hdg]; dsimp [g, f]; field_simp
  constructor
  · obtain ⟨A, B, C, D, h, h'⟩ := exists_mobius_of_schwarzian_eq isOpen_univ isPreconnected_univ
      (Set.univ_nonempty : (univ : Set ℝ).Nonempty) (f := f) (g := g) (by dsimp [f]; fun_prop)
      (by dsimp [g]; fun_prop) (fun x _ => by rw [hdf]; exact exp_pos x)
      (fun x _ => by rw [hdg]; exact exp_pos (-x)) he
    exact ⟨A, B, C, D, h, fun x => h' x (mem_univ _)⟩
  · rintro ⟨u, v, h⟩; have h₀ := h 0; have h₁ := h (log 2); have h₂ := h (log 4)
    norm_num [f, g, exp_neg, exp_log] at h₀ h₁ h₂; linarith
