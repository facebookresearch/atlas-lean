/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.BenjaminiHochberg
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Benjamini–Hochberg reporting on a product-indexed family -/

@[expose] public section

namespace MathlibExt.Probability.Statistics.MultipleTesting

/-- The inclusive Benjamini–Hochberg rejection set at level `α`, computed **jointly** over
all `p × q` supplied pairs: reject `i` when `pv i ≤ α * k / (p*q)`, where `k` is the largest
qualifying step-up index for that one family. Selecting fewer rows before the adjustment
changes the family and may change the answer. -/
noncomputable def productBHRejections {p q : ℕ} (α : Set.Icc (0 : ℝ) 1)
    (pv : Fin p × Fin q → Set.Icc (0 : ℝ) 1) : Finset (Fin p × Fin q) :=
  (bhRejections α fun i => (pv (finProdFinEquiv.symm i) : ℝ)).map finProdFinEquiv.symm.toEmbedding

/-- Strict BH reporting excludes the equality boundary: a pair must already be in the
joint rejection set at some smaller nonnegative level. -/
noncomputable def strictProductBHRejections {p q : ℕ} (α : Set.Icc (0 : ℝ) 1)
    (pv : Fin p × Fin q → Set.Icc (0 : ℝ) 1) : Finset (Fin p × Fin q) := by
  classical
  exact Finset.univ.filter fun i => ∃ t : Set.Icc (0 : ℝ) 1, t < α ∧ i ∈ productBHRejections t pv

/-- Joint testing uses one step-up index over the whole product, not a separate index for
each row or column. -/
theorem mem_productBHRejections {p q : ℕ} (α : Set.Icc (0 : ℝ) 1)
    (pv : Fin p × Fin q → Set.Icc (0 : ℝ) 1) (i : Fin p × Fin q) :
    i ∈ productBHRejections α pv ↔ (pv i : ℝ) ≤ (α : ℝ) *
      bhIndex α (fun j => (pv (finProdFinEquiv.symm j) : ℝ)) / (p * q : ℕ) := by
  let e : Fin p × Fin q ≃ Fin (p * q) := finProdFinEquiv
  change i ∈ (bhRejections α fun j => (pv (e.symm j) : ℝ)).map e.symm.toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (Finset.mem_filter.mp hj).2
  · intro hi
    refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.symm_apply_apply i⟩
    simpa only [Equiv.symm_apply_apply] using hi

private theorem numBelow_perm {n : ℕ} (e : Equiv.Perm (Fin n)) (v : Fin n → ℝ) (t : ℝ) :
    numBelow (v ∘ e) t = numBelow v t := by
  unfold numBelow
  rw [← Finset.card_map (s := Finset.univ.filter (fun i => (v ∘ e) i ≤ t)) e.toEmbedding,
    Finset.map_filter, Finset.map_univ_equiv]
  simp

/-- Product-indexed inclusive BH is the same as a single BH adjustment over a result table if
its **entire** row set is in bijection `rows` with the pairs and the nominal p-values agree
under that bijection. Row order is irrelevant; omitting a row is not a permutation. -/
theorem mem_productBHRejections_iff_row {p q : ℕ} (α : Set.Icc (0 : ℝ) 1)
    (pv : Fin p × Fin q → Set.Icc (0 : ℝ) 1) (rows : Fin p × Fin q ≃ Fin (p * q))
    (v : Fin (p * q) → ℝ) (same : ∀ i, (pv i : ℝ) = v (rows i)) (i : Fin p × Fin q) :
    i ∈ productBHRejections α pv ↔ rows i ∈ bhRejections α v := by
  let e : Equiv.Perm (Fin (p * q)) := finProdFinEquiv.symm.trans rows
  have hp : (fun j => (pv (finProdFinEquiv.symm j) : ℝ)) = v ∘ e :=
    funext fun j => same (finProdFinEquiv.symm j)
  have hk : bhIndex α (v ∘ e) = bhIndex α v := by
    simp only [bhIndex, numBelow_perm]
  rw [mem_productBHRejections, hp, hk, same]
  simp [bhRejections]

end MathlibExt.Probability.Statistics.MultipleTesting
