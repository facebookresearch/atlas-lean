/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Data.Fin.VecNotation

/-!
# Decreasing subsequences in permutations partitioned into increasing subsequences

The least-unseen result is promoted and generalized from this repository's FormalizedPapers
formalization, `FormalizedPapers.Combinatorics.Istrate2015.TCPBuffer.Main`. It formalizes the
least-unseen consequence of Lemma 2 in Gabriel Istrate, *Identifying Almost Sorted Permutations
from TCP Buffer Dynamics* (2015).
-/

namespace Equiv.Perm

open Function _root_.Set

/-- If a permutation is increasing on each of `k + 1` color classes, the last value of a
decreasing subsequence of length `k + 1` is the least value absent from the strict prefix
before its last position. The suffix includes that last position. -/
public theorem isLeast_image_Ici_of_decreasing_subsequence {n k : ℕ} (σ : Perm (Fin n))
    {color : Fin n → Fin (k + 1)} (hcolor : ∀ c, StrictMonoOn σ (color ⁻¹' {c}))
    {p : Fin (k + 1) → Fin n} (hp : StrictMono p) (hdec : StrictAnti (σ ∘ p)) :
    IsLeast (σ '' Ici (p (Fin.last k))) (σ (p (Fin.last k))) := by
  have increase {a b : Fin n} (hab : a < b) (hc : color a = color b) : σ a < σ b :=
    hcolor (color b) hc rfl hab
  have colors_injective : Injective (color ∘ p) := by
    intro a b hab
    rcases lt_trichotomy a b with h | h | h
    · exact ((hdec h).not_gt (increase (hp h) hab)).elim
    · exact h
    · exact ((hdec h).not_gt (increase (hp h) hab.symm)).elim
  refine ⟨⟨p (Fin.last k), mem_Ici.mpr le_rfl, rfl⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  refine le_of_not_gt fun hlt => ?_
  have hlast : p (Fin.last k) < j := (mem_Ici.mp hj).lt_of_ne fun h => hlt.ne (congrArg σ h.symm)
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective colors_injective (color j)
  have haj : p a < j := (hp.monotone (Fin.le_last a)).trans_lt hlast
  exact (hlt.trans_le (hdec.antitone (Fin.le_last a))).not_gt (increase haj ha)

/-- With an increasing three-color cover, the endpoint of a decreasing triple is the minimum
of the values at or after its position, equivalently the least value absent from the preceding
prefix. -/
public theorem eq_min'_map_Ici_of_decreasing_triple {n : ℕ} (σ : Perm (Fin n))
    (hcover : ∃ color : Fin n → Fin 3, ∀ c, StrictMonoOn σ (color ⁻¹' {c}))
    {p₁ p₂ i : Fin n} (hp₁₂ : p₁ < p₂) (hp₂i : p₂ < i)
    (hdec₁ : σ p₂ < σ p₁) (hdec₂ : σ i < σ p₂) :
    σ i = ((Finset.Ici i).map σ.toEmbedding).min' (Finset.nonempty_Ici.map) := by
  obtain ⟨color, hcolor⟩ := hcover
  let p : Fin 3 → Fin n := ![p₁, p₂, i]
  have hp : StrictMono p := Fin.strictMono_iff_lt_succ.mpr (Fin.forall_fin_two.mpr ⟨hp₁₂, hp₂i⟩)
  have hdec : StrictAnti (σ ∘ p) :=
    Fin.strictAnti_iff_succ_lt.mpr (Fin.forall_fin_two.mpr ⟨hdec₁, hdec₂⟩)
  have hleast : IsLeast (σ '' Ici i) (σ i) :=
    σ.isLeast_image_Ici_of_decreasing_subsequence hcolor hp hdec
  have hmin := Finset.isLeast_min' ((Finset.Ici i).map σ.toEmbedding) (Finset.nonempty_Ici.map)
  rw [Finset.coe_map, Finset.coe_Ici] at hmin
  exact hleast.unique hmin

end Equiv.Perm
