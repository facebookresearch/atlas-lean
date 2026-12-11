/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.OptimalMoebius.DGRuling

/-!
# Paper Moebius bands: the set of bent points

This file packages the differential geometry of a Moebius band map $f$ (`MoebiusHyp`) into the
properties of its non-flat set $U$ (points of the strip where the second derivative of $f$ does
not vanish) that the foliation argument uses (`MoebiusHyp.exists_bendSet`):

1. every point of $U$ in the open strip lies on a ruling contained in $U$ (Schwartz's Lemma 2.2);
2. a point on two different rulings is not in $U$;
3. $f$ is affine on the closure of every open convex region of the open strip missing $U$;
4. $U$ is relatively open in the strip, invariant under the glide reflection, and nonempty.
-/

@[expose] public section

namespace MathlibExt.Geometry.OptimalMoebius

open ContDiff Set

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

lemma mem_strip_of_glide_mem_strip {a : ℝ} {x : ℝ²} (hx : glide a x ∈ strip) : x ∈ strip := by
  simp only [strip, mem_ofPred_eq, mem_Icc, glide] at hx ⊢
  simp only [Fin.isValue, Matrix.cons_val_zero] at hx
  constructor <;> linarith [hx.1, hx.2]

/-- **The bent set of a Moebius band.** The non-flat set of a Moebius band map has the properties
used by the foliation argument: rulings through its interior points, no crossing of rulings at
its points, affineness off it, relative openness, glide invariance and non-emptiness. -/
theorem MoebiusHyp.exists_bendSet {a : ℝ} {f : ℝ² → ℝ³} (ha : 0 < a) (hf : MoebiusHyp a f) :
    ∃ U : Set ℝ²,
      (∀ p ∈ U, 0 < p 0 → p 0 < 1 → ∃ y₀ y₁, IsRuling f y₀ y₁ ∧
        p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] ∧ segment ℝ !₂[0, y₀] !₂[1, y₁] ⊆ U) ∧
      (∀ (y₀ y₁ z₀ z₁ : ℝ) (p : ℝ²), IsRuling f y₀ y₁ → IsRuling f z₀ z₁ →
        (y₀, y₁) ≠ (z₀, z₁) → p ∈ segment ℝ !₂[0, y₀] !₂[1, y₁] →
        p ∈ segment ℝ !₂[0, z₀] !₂[1, z₁] → p ∉ U) ∧
      (∀ V : Set ℝ², IsOpen V → Convex ℝ V → (∀ p ∈ V, 0 < p 0 ∧ p 0 < 1) → Disjoint V U →
        ∀ p ∈ closure V, ∀ q ∈ closure V, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          f (AffineMap.lineMap p q t) = AffineMap.lineMap (f p) (f q) t) ∧
      (∃ O : Set ℝ², IsOpen O ∧ U = O ∩ strip) ∧ (∀ p, glide a p ∈ U ↔ p ∈ U) ∧
      U.Nonempty := by
  refine ⟨nonflatSet f, fun p hp hp0 hp1 => exists_ruling_of_mem_nonflatSet hf ha hp0 hp1 hp,
    fun y₀ y₁ z₀ z₁ p hy hz hne hpy hpz =>
      not_mem_nonflatSet_of_rulings hf.smooth hf.isometry hy hz hne hpy hpz,
    fun V hVo hVc hVs hVU p hp q hq t ht => ?_, nonflatSet_eq_inter hf.smooth, fun p => ?_,
    nonflatSet_nonempty hf⟩
  · refine lineMap_of_flat hf.smooth hVo hVc (fun x hx => ?_)
      (Set.disjoint_iff_inter_eq_empty.1 hVU) hp hq ht
    rw [interior_strip]
    exact hVs x hx
  · by_cases hps : p ∈ strip
    · exact glide_mem_nonflatSet_iff hf.smooth hf.periodic hps
    · exact iff_of_false (fun h => hps (mem_strip_of_glide_mem_strip h.1)) (fun h => hps h.1)

end MathlibExt.Geometry.OptimalMoebius
