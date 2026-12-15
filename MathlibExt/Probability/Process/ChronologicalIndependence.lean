/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure
import Mathlib.Data.Finset.Max

/-! # Building independence in chronological order -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace ProbabilityTheory

-- Factoring successive fresh draws from an initial input. If each draw is independent of the
-- initial input and all strictly preceding draws together, every finite collection of coordinate
-- events factors, including any measurable event of the initial input.
--
-- Source: derived here by removing the latest draw from a finite collection.
theorem measure_inter_finite_draws_eq_mul_prod {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω}
    {I : Ω → E} {W : ℕ → Ω → F}
    (h : ∀ m : ℕ, IndepFun (fun ω ↦ (I ω, fun j : Fin m ↦ W j.val ω)) (W m) P)
    {A : Set E} (hA : MeasurableSet A) (S : Finset ℕ) (B : ℕ → Set F)
    (hB : ∀ m ∈ S, MeasurableSet (B m)) :
    P (I ⁻¹' A ∩ ⋂ j ∈ S, W j ⁻¹' B j) = P (I ⁻¹' A) * ∏ j ∈ S, P (W j ⁻¹' B j) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert m S hS ih =>
    have hn : m ∉ S := fun hm ↦ (hS m hm).false
    have hBs (j : ℕ) (hj : j ∈ S) := hB j (Finset.mem_insert_of_mem hj)
    let D : Set (E × (Fin m → F)) := Prod.fst ⁻¹' A ∩
      ⋂ j : S, (fun y : E × (Fin m → F) ↦ y.2 ⟨j.val, hS j.val j.property⟩) ⁻¹' B j.val
    have hD : MeasurableSet D := (measurable_fst hA).inter
      (MeasurableSet.iInter fun j : S ↦
        ((measurable_pi_apply (⟨j.val, hS j.val j.property⟩ : Fin m)).comp measurable_snd)
          (hBs j.val j.2))
    have hview : (fun ω ↦ (I ω, fun j : Fin m ↦ W j.val ω)) ⁻¹' D =
        I ⁻¹' A ∩ ⋂ j ∈ S, W j ⁻¹' B j := by
      ext ω
      simp [D]
    have hfact := (h m).measure_inter_preimage_eq_mul D (B m) hD
      (hB m (Finset.mem_insert_self m S))
    rw [hview, ih hBs] at hfact
    have hsets : (I ⁻¹' A ∩ ⋂ j ∈ insert m S, W j ⁻¹' B j) =
        (I ⁻¹' A ∩ ⋂ j ∈ S, W j ⁻¹' B j) ∩ W m ⁻¹' B m := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_insert, or_imp, forall_and,
        forall_eq]
      tauto
    rw [hsets, hfact, Finset.prod_insert hn]
    ac_rfl

/-- **Independence from each preceding prefix.**
Let $(W_m)_{m\in\mathbb N}$ be maps from a probability space to a measurable space.
If each $W_m$ is independent of the vector $(W_j)_{j<m}$, with its product sigma-algebra,
then the whole family $(W_m)_{m\in\mathbb N}$ is mutually independent.

Source: derived here from finite coordinate event factorization. -/
theorem iIndepFun_nat_of_indepFun_prefix {Ω F : Type*} [MeasurableSpace Ω] [MeasurableSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → F}
    (h : ∀ m : ℕ, IndepFun (fun ω (j : Fin m) ↦ W j.val ω) (W m) P) : iIndepFun W P := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S B hB ↦ ?_
  have hh (m : ℕ) : IndepFun (fun ω ↦ ((), fun j : Fin m ↦ W j.val ω)) (W m) P :=
    (h m).comp (measurable_const.prodMk measurable_id) measurable_id
  simpa only [preimage_univ, univ_inter, measure_univ, one_mul] using
    measure_inter_finite_draws_eq_mul_prod hh (A := Set.univ) MeasurableSet.univ S B hB

/-- **Joint law of an initial input and successive independent draws.**
On a probability space with measure $P$, let $I$ take values in a measurable space $E$ and
have law $\mu_0$. Let each measurable $W_m$ take values in a measurable space $F$ and have
probability law $\mu_m$. Assume $W_m$ is independent of $(I,(W_j)_{j<m})$ for each
$m\in\mathbb N$. Then $(I,(W_m)_{m\in\mathbb N})$ has law
$\mu_0\otimes\bigotimes_{m\in\mathbb N}\mu_m$ on the product sigma-algebra.

Source: derived here from the finite-coordinate laws. -/
theorem hasLaw_initial_and_fresh_sequence {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Ω → E} {W : ℕ → Ω → F} {μ₀ : Measure E}
    {μ : ℕ → Measure F} [∀ j, IsProbabilityMeasure (μ j)]
    (hl : HasLaw I μ₀ P) (hW : ∀ m, Measurable (W m))
    (hlW : ∀ m, HasLaw (W m) (μ m) P)
    (h : ∀ m : ℕ, IndepFun (fun ω ↦ (I ω, fun j : Fin m ↦ W j.val ω)) (W m) P) :
    HasLaw (fun ω ↦ (I ω, fun m ↦ W m ω)) (μ₀.prod (Measure.infinitePi μ)) P := by
  let V (ω : Ω) (m : ℕ) := W m ω
  have hV : Measurable V := Measurable.of_eval hW
  have hf (A : Set E) (hA : MeasurableSet A) (C : Set (ℕ → F)) (hC : MeasurableSet C) :
      P (I ⁻¹' A ∩ V ⁻¹' C) = P (I ⁻¹' A) * Measure.infinitePi μ C := by
    let D := I ⁻¹' A
    by_cases hz : P D = 0
    · change P (D ∩ V ⁻¹' C) = P D * Measure.infinitePi μ C
      rw [hz, zero_mul]
      exact le_antisymm ((measure_mono inter_subset_left).trans_eq hz) zero_le
    have ht : P D ≠ ⊤ := measure_ne_top P D
    let Q := (P D)⁻¹ • (P.restrict D).map V
    have heq : Q = Measure.infinitePi μ := by
      apply Measure.eq_infinitePi μ
      intro S B hB
      have hB' : MeasurableSet ((↑S : Set ℕ).pi B) :=
        MeasurableSet.pi S.countable_toSet fun j _ ↦ hB j
      have he : V ⁻¹' ((↑S : Set ℕ).pi B) = ⋂ j ∈ S, W j ⁻¹' B j := by
        ext ω
        simp [Set.mem_pi, V]
      change ((P D)⁻¹ • (P.restrict D).map V) ((↑S : Set ℕ).pi B) = _
      rw [smul_apply, smul_eq_mul, Measure.map_apply hV hB', Measure.restrict_apply (hV hB'),
        inter_comm, he, measure_inter_finite_draws_eq_mul_prod h hA S B (fun j _ ↦ hB j)]
      change (P D)⁻¹ * (P D * ∏ j ∈ S, P (W j ⁻¹' B j)) = _
      rw [← mul_assoc, ENNReal.inv_mul_cancel hz ht, one_mul]
      exact Finset.prod_congr rfl (fun j _ ↦ (hlW j).measure_eq (p := (· ∈ B j)) (hB j))
    rw [← heq]
    change P (D ∩ V ⁻¹' C) = P D * ((P D)⁻¹ • (P.restrict D).map V) C
    rw [smul_apply, smul_eq_mul, Measure.map_apply hV hC, Measure.restrict_apply (hV hC),
      ← mul_assoc, ENNReal.mul_inv_cancel hz ht, one_mul, inter_comm]
  have hlV : HasLaw V (Measure.infinitePi μ) P := by
    refine ⟨hV.aemeasurable, Measure.ext fun C hC ↦ ?_⟩
    rw [Measure.map_apply hV hC]
    simpa only [preimage_univ, univ_inter, measure_univ, one_mul] using
      hf univ MeasurableSet.univ C hC
  refine IndepFun.hasLaw_prod hl hlV (indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_)
  intro A C hA hC
  have he : P (V ⁻¹' C) = Measure.infinitePi μ C := hlV.measure_eq (p := (· ∈ C)) hC
  rw [he]
  exact hf A hA C hC

end ProbabilityTheory
