/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetBannerFreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance Graph
  TriangleFreeIndependentSetFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TriangleFreeIndependentSetInstance) :
    independentSetBannerFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ TriangleFreeIndependentSetFeasible i := by
  simp [independentSetBannerFreeDec, bitDecode_bitEncode]

private theorem adj_iff (i : TriangleFreeIndependentSetInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

private instance (i : TriangleFreeIndependentSetInstance) : DecidableRel (Graph i).Adj :=
  fun u v => decidable_of_iff _ (adj_iff i u v).symm

/-- A finset with no two adjacent members is independent. -/
private theorem indep_of (i : TriangleFreeIndependentSetInstance) (s : Finset (Fin i.1))
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ¬ (Graph i).Adj u v) :
    (Graph i).IsIndepSet (s : Set (Fin i.1)) :=
  fun u hu v hv huv => h u hu v hv huv


/-- The path `0 - 1 - 2 - 3` with bound `K = 2`. -/
private abbrev p4 : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 2)

/-- The same path with bound `K = 3`. -/
private abbrev p4Three : TriangleFreeIndependentSetInstance :=
  (4, [(0, 1), (1, 2), (2, 3)], 3)

/-- The banner `P` itself (the 4-cycle `0, 1, 3, 2` with `4` hanging at `2`), with `K = 3`. -/
private abbrev banner : TriangleFreeIndependentSetInstance :=
  (5, [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4)], 3)

/-- Four vertices leave no room for an induced banner, which has five. -/
private theorem free_of_card (i : TriangleFreeIndependentSetInstance) (h : i.1 < 5) :
    ¬ graphP.IsIndContained (Graph i) := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The vertices `0` and `2` are independent. -/
private theorem p4_feasible : TriangleFreeIndependentSetFeasible p4 :=
  ⟨{0, 2}, by decide, indep_of _ _ (by decide)⟩

/-- Any three vertices of the path include two consecutive ones. -/
private theorem p4Three_infeasible : ¬ TriangleFreeIndependentSetFeasible p4Three := by
  rintro ⟨s, hs, hind⟩
  have h : ∀ s : Finset (Fin 4), 3 ≤ s.card → ∃ u ∈ s, ∃ w ∈ s, (Graph p4Three).Adj u w := by
    decide
  obtain ⟨u, hu, w, hw, huw⟩ := h s hs
  exact hind hu hw huw.ne huw

/-- The vertices `0`, `3` and `4` of the banner are independent. -/
private theorem banner_feasible : TriangleFreeIndependentSetFeasible banner :=
  ⟨{0, 3, 4}, by decide, indep_of _ _ (by decide)⟩

/-- The banner as listed is `graphP`: its five edges in the same order. -/
example : graphP = Graph banner := rfl

/-- The decision problem accepts the path with `K = 2`. -/
example : independentSetBannerFreeDec (bitEncode p4) = true := by
  have hw : WellFormed p4 := ⟨by decide, free_of_card _ (by decide), by decide, by decide⟩
  simp [independentSetBannerFreeDec, bitDecode_bitEncode, hw, p4_feasible]

/-- The path with `K = 3` is well formed but has no independent set of size `3`: rejected. -/
example : independentSetBannerFreeDec (bitEncode p4Three) = false := by
  have hw : WellFormed p4Three := ⟨by decide, free_of_card _ (by decide), by decide, by decide⟩
  simp [independentSetBannerFreeDec, bitDecode_bitEncode, hw, p4Three_infeasible]

/-- The banner has the independent set `{0, 3, 4}`, but it contains itself as an induced
subgraph, so the problem rejects it. -/
example : TriangleFreeIndependentSetFeasible banner ∧
    independentSetBannerFreeDec (bitEncode banner) = false := by
  have hc : graphP.IsIndContained (Graph banner) := by rw [show Graph banner = graphP from rfl]
  have hw : ¬ WellFormed banner := fun h => h.2.1 hc
  exact ⟨banner_feasible, by simp [independentSetBannerFreeDec, bitDecode_bitEncode, hw]⟩

/-- A bound above the vertex count is malformed. -/
example : ¬ WellFormed ((4, [(0, 1), (1, 2), (2, 3)], 5) : TriangleFreeIndependentSetInstance) :=
  fun h => absurd h.2.2.2 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : independentSetBannerFreeDec [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [independentSetBannerFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetBannerFree
