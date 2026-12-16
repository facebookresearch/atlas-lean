/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonAppendCount
public import Mathlib.Probability.ProductMeasure

/-! # Constructing a common count path from one split-driver block -/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal

namespace ProbabilityTheory

open PoissonProcess

-- Group independent coordinates by the first index in a finite rectangle.
private lemma indepFun_grouped {Ω ι κ E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [Finite ι] [Finite κ] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ι × κ → Ω → E} (hi : iIndepFun f P) (hm : ∀ i, Measurable (f i)) :
    iIndepFun (fun i ω j ↦ f (i, j) ω) P := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  let μ (i : ι) (j : κ) := P.map (f (i, j))
  let (i : ι) (j : κ) : IsProbabilityMeasure (μ i j) :=
    inferInstanceAs (IsProbabilityMeasure (P.map (f (i, j))))
  have h : HasLaw (fun ω p ↦ f p ω) (Measure.pi fun p : ι × κ ↦ μ p.1 p.2) P :=
    hi.hasLaw_pi fun p ↦ hasLaw_map (hm p).aemeasurable
  have he := Measure.infinitePi_map_curry μ
  simp only [Measure.infinitePi_eq_pi] at he
  have h' : HasLaw (fun ω i j ↦ f (i, j) ω) (Measure.pi fun i ↦ Measure.pi (μ i)) P :=
    (HasLaw.mk (MeasurableEquiv.curry ι κ E).measurable.aemeasurable he).comp h
  exact (iIndepFun_iff_hasLaw_pi_pi (fun i ↦
    (measurePreserving_eval (fun j ↦ Measure.pi (μ j)) i).hasLaw.comp h')).mpr h'

-- From the common split clock and the residual clock of the faster component, construct one
-- common reaction path with a switch at the smaller frozen rate times the cell length.
noncomputable def commonCellDrivers {ι : Type*} (a b : ι → ℝ≥0) (Δ : ℝ≥0)
    (w : Fin 3 × ι → ℝ≥0 → ℕ) (k : ι) : ℝ≥0 → ℕ :=
  appendCount (min (a k) (b k) * Δ) (w (0, k), w (if b k ≤ a k then 1 else 2, k))

lemma measurable_commonCellDrivers {ι : Type*} (a b : ι → ℝ≥0) (Δ : ℝ≥0) :
    Measurable (commonCellDrivers a b Δ) := by
  apply Measurable.of_eval
  intro k
  exact (measurable_appendCount _).comp
    ((measurable_pi_apply (0, k)).prodMk (measurable_pi_apply (if b k ≤ a k then 1 else 2, k)))

-- Correct driver law for a common reaction cell sampled from a split block. For fixed starting
-- rates, concatenate each common driver with the independent residual driver on the faster side.
-- The resulting common paths have the independent unit Poisson path law across reactions, with no
-- restriction on which side is faster or whether their rates coincide.
--
-- Source: derived here by concatenating independent Poisson paths reaction by reaction.
theorem hasLaw_commonCellDrivers {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Fin 3 × ι → ℝ≥0 → Ω → ℕ}
    (hN : ∀ i, IsPoissonProcess (N i) 1 P) (hm : ∀ i t, Measurable (N i t))
    (hi : iIndepFun (fun i ω t ↦ N i t ω) P) (a b : ι → ℝ≥0) (Δ : ℝ≥0) :
    HasLaw (fun ω ↦ commonCellDrivers a b Δ (fun i t ↦ N i t ω))
      (Measure.pi fun k ↦ P.map fun ω t ↦ N (0, k) t ω) P := by
  let side (k : ι) : Fin 3 := if b k ≤ a k then 1 else 2
  have hs (k : ι) : (0 : Fin 3) ≠ side k := by unfold side; split <;> decide
  let f (p : ι × Fin 3) (ω : Ω) (t : ℝ≥0) := N (p.2, p.1) t ω
  have hif : iIndepFun f P := hi.precomp (g := Prod.swap) Prod.swap_injective
  have hgroups := indepFun_grouped hif (fun i ↦ Measurable.of_eval (hm (i.2, i.1)))
  let F (k : ι) (w : Fin 3 → ℝ≥0 → ℕ) :=
    appendCount (min (a k) (b k) * Δ) (w 0, w (side k))
  have hF (k : ι) : Measurable (F k) := (measurable_appendCount _).comp
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply (side k)))
  refine (hgroups.comp F hF).hasLaw_pi fun k ↦ ?_
  have hne : ((0 : Fin 3), k) ≠ (side k, k) := fun h ↦ hs k (congrArg Prod.fst h)
  exact hasLaw_appendCount (hN (0, k)) (hN (side k, k)) (hm (0, k)) (hm (side k, k))
    (hi.indepFun hne) _

-- The frozen common and split counts agree. With the local driver assembled by
-- `commonCellDrivers`, each component has exactly the same frozen count as the sum of its common
-- and residual split counts. This holds also when the frozen rates tie or the cell has length
-- zero.
--
-- Source: derived here by evaluating on the two sides of the splice.
theorem commonCellDrivers_frozen_counts {ι : Type*} (a b : ι → ℝ≥0) (Δ : ℝ≥0)
    (w : Fin 3 × ι → ℝ≥0 → ℕ) (h0 : ∀ i, w i 0 = 0) (k : ι) :
    let c := min (a k) (b k)
    commonCellDrivers a b Δ w k (a k * Δ) = w (0, k) (c * Δ) + w (1, k) ((a k - c) * Δ) ∧
    commonCellDrivers a b Δ w k (b k * Δ) = w (0, k) (c * Δ) + w (2, k) ((b k - c) * Δ) := by
  by_cases h : b k ≤ a k
  · have hle : b k * Δ ≤ a k * Δ := mul_le_mul_of_nonneg_right h zero_le
    simp only [commonCellDrivers, min_eq_right h, ite_eq_left h, tsub_self, zero_mul, h0, add_zero]
    refine ⟨?_, (appendCount_at_common_and_larger (w (0, k)) (w (1, k)) hle).1⟩
    rw [appendCount_at_larger _ _ (h0 _) hle, tsub_mul]
  · have hle : a k * Δ ≤ b k * Δ := mul_le_mul_of_nonneg_right (le_of_not_ge h) zero_le
    simp only [commonCellDrivers, min_eq_left (le_of_not_ge h), ite_eq_right h,
      tsub_self, zero_mul, h0, add_zero]
    refine ⟨(appendCount_at_common_and_larger (w (0, k)) (w (2, k)) hle).1, ?_⟩
    rw [appendCount_at_larger _ _ (h0 _) hle, tsub_mul]

-- A shared cell's envelope is bounded by the split block's envelope. On a fixed common cap `u` no
-- smaller than any splice point, the number of events observed by the new common paths is at most
-- the total number in the three split paths per reaction at that cap.
--
-- Source: derived here by bounding the two pieces of each concatenated path by the full cap.
theorem commonCellDrivers_sum_le {ι : Type*} [Fintype ι] (a b : ι → ℝ≥0) (Δ u : ℝ≥0)
    (w : Fin 3 × ι → ℝ≥0 → ℕ) (hm : ∀ i, Monotone (w i))
    (hcap : ∀ k, min (a k) (b k) * Δ ≤ u) :
    ∑ k, commonCellDrivers a b Δ w k u ≤ ∑ i, w i u := by
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_le_sum
  intro k _
  rw [Fin.sum_univ_three]
  let c := min (a k) (b k) * Δ
  let side : Fin 3 := if b k ≤ a k then 1 else 2
  change appendCount c (w (0, k), w (side, k)) u ≤ w (0, k) u + w (1, k) u + w (2, k) u
  by_cases he : u ≤ c
  · simp only [appendCount, ite_eq_left he]
    omega
  · rw [appendCount, ite_eq_right he]
    have h₁ : w (0, k) c ≤ w (0, k) u := hm (0, k) (hcap k)
    have h₂ : w (side, k) (u - c) ≤ w (side, k) u := hm (side, k) tsub_le_self
    by_cases h : b k ≤ a k
    · simp only [side, ite_eq_left h] at h₂ ⊢
      omega
    · simp only [side, ite_eq_right h] at h₂ ⊢
      omega

end ProbabilityTheory
