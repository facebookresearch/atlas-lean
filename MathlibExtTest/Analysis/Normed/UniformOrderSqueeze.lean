/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Normed.UniformOrderSqueeze
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.NormNum

open Set Filter MathlibExt.OrderSqueeze
open scoped Topology

private lemma real_normal : HasNormalBound (ConvexCone.positive ℝ ℝ) := by
  refine ⟨1, zero_le_one, fun u hu v hv ↦ ?_⟩
  change 0 ≤ u at hu; change 0 ≤ v at hv
  simp only [Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg (add_nonneg hu hv), one_mul]
  linarith

-- Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.8, p. 233: the nonnegative real
-- cone gives the squeeze property on [a,b] without assuming continuity of the functions.
example {a b : ℝ} (hab : a ≤ b) (f g h : ℕ → Icc a b → ℝ) (L : Icc a b → ℝ)
    (ord : ∀ n x, f n x ≤ g n x ∧ g n x ≤ h n x)
    (hf : TendstoUniformly f L atTop) (hh : TendstoUniformly h L atTop) :
    TendstoUniformly g L atTop := by
  let : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  exact (normal_iff_uniform_squeeze (ConvexCone.positive ℝ ℝ) _).mp real_normal f g h L
    (fun n x ↦ ⟨sub_nonneg.mpr (ord n x).1, sub_nonneg.mpr (ord n x).2⟩) hf hh

-- Tiny sums of nonnegative reals cannot have a first summand of norm one.
example : ¬(∀ ε : ℝ, 0 < ε → ∃ u ∈ ConvexCone.positive ℝ ℝ, ∃ v ∈ ConvexCone.positive ℝ ℝ,
    ‖u‖ = 1 ∧ ‖u+v‖ < ε) := fun h ↦ (not_normal_iff_cancellation _).mpr h real_normal

-- In the whole real line as a cone, exact cancellation witnesses failure of normality.
private theorem whole_bad : ¬ HasNormalBound (⊤ : ConvexCone ℝ ℝ) := by
  apply (not_normal_iff_cancellation _).mpr; intro ε hε
  exact ⟨1, by simp, -1, by simp, by norm_num, by simpa using hε⟩

-- Conversely, failure of normality supplies a unit summand in a pair with sum smaller than 1/10.
example : ∃ u ∈ (⊤ : ConvexCone ℝ ℝ), ∃ v ∈ (⊤ : ConvexCone ℝ ℝ),
    ‖u‖ = 1 ∧ ‖u + v‖ < 1 / 10 :=
  (not_normal_iff_cancellation _).mp whole_bad (1 / 10) (by norm_num)

-- Even a one-point domain suffices to detect this failure of the squeeze property.
example : ¬ (∀ (f g h : ℕ → Unit → ℝ) (L : Unit → ℝ),
    (∀ n x, g n x - f n x ∈ (⊤ : ConvexCone ℝ ℝ) ∧ h n x - g n x ∈ (⊤ : ConvexCone ℝ ℝ)) →
    TendstoUniformly f L atTop → TendstoUniformly h L atTop → TendstoUniformly g L atTop) :=
  fun h ↦ whole_bad ((normal_iff_uniform_squeeze _ Unit).mpr h)

-- In the nonnegative cone the absolute-series comparison works; for the whole line it cannot.
example : (∀ u v : ℕ → ℝ, (∀ n, u n ∈ ConvexCone.positive ℝ ℝ ∧ v n ∈ ConvexCone.positive ℝ ℝ) →
    Summable (fun n ↦ ‖u n + v n‖) → Summable (fun n ↦ ‖u n‖)) ∧
    ¬ (∀ u v : ℕ → ℝ, (∀ n, u n ∈ (⊤ : ConvexCone ℝ ℝ) ∧ v n ∈ (⊤ : ConvexCone ℝ ℝ)) →
      Summable (fun n ↦ ‖u n + v n‖) → Summable (fun n ↦ ‖u n‖)) :=
  ⟨(normal_iff_summable_norms _).mp real_normal,
    fun h ↦ whole_bad ((normal_iff_summable_norms _).mpr h)⟩

-- The bounded-interval test distinguishes the same two closed cones.
example : (∀ y ∈ ConvexCone.positive ℝ ℝ, Bornology.IsBounded
    {x | x ∈ ConvexCone.positive ℝ ℝ ∧ y-x ∈ ConvexCone.positive ℝ ℝ}) ∧
    ¬(∀ y ∈ (⊤ : ConvexCone ℝ ℝ), Bornology.IsBounded
      {x | x ∈ (⊤ : ConvexCone ℝ ℝ) ∧ y-x ∈ (⊤ : ConvexCone ℝ ℝ)}) := by
  refine ⟨(normal_iff_bounded_intervals (ConvexCone.positive ℝ ℝ) isClosed_Ici
    (show 0 ≤ (0 : ℝ) from le_rfl)).mp real_normal, fun h ↦ whole_bad ?_⟩
  apply (normal_iff_bounded_intervals (⊤ : ConvexCone ℝ ℝ) isClosed_univ (by exact mem_univ 0)).mpr
  exact h

-- The coordinatewise positive cone in ℝ³ has a normality constant of one for the supremum norm.
example : HasNormalBound (ConvexCone.positive ℝ (Fin 3 → ℝ)) := by
  refine ⟨1, zero_le_one, fun u hu v hv ↦ ?_⟩
  change 0 ≤ u at hu; change 0 ≤ v at hv
  rw [one_mul]; apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg hu, abs_of_nonneg (add_nonneg hu hv)]; exact le_add_of_nonneg_right hv

-- A cone can exclude all nonzero opposite pairs yet still lack a normality bound.
example : ∃ P : ConvexCone ℝ (ℝ × ℝ), P.Pointed ∧ P.Salient ∧ ¬ HasNormalBound P := by
  let P : ConvexCone ℝ (ℝ × ℝ) := {
    carrier := {x | 0 < x.1 ∨ x = 0}
    smul_mem' := by
      intro c hc x hx; rcases hx with h | rfl
      · exact Or.inl (mul_pos hc h)
      · exact Or.inr (smul_zero c)
    add_mem' := by
      intro x hx y hy; rcases hx with h | rfl
      · rcases hy with k | rfl
        · exact Or.inl (add_pos h k)
        · simpa using Or.inl h
      · simpa using hy }
  refine ⟨P, Or.inr rfl, ?_, ?_⟩
  · intro x hx hn hneg; rcases hx with h | h; swap; exact hn h
    rcases hneg with h' | h'
    · exact (neg_nonpos.mpr h.le).not_gt h'
    · exact hn (neg_eq_zero.mp h')
  · rintro ⟨K, hK, b⟩
    have h := b (1, 2*K+1) (Or.inl zero_lt_one) (1, -(2*K+1)) (Or.inl zero_lt_one)
    change max |(1 : ℝ)| |2*K+1| ≤ K * max |(1 : ℝ)+1| |(2*K+1) + -(2*K+1)| at h
    have pos : 0 ≤ 2*K+1 := by linarith
    norm_num [abs_of_nonneg pos] at h
    linarith [le_max_right (1 : ℝ) (2*K+1)]
