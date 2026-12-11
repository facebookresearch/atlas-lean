/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Separation.Hausdorff

/-!
# The invariant core of a compact trapping set

The integer-time images suffice even for a continuous-time semiflow. Compactness is
needed for surjectivity on their intersection, not just for forward invariance.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace Flow

/-- For a continuous semiflow `φ` of nonnegative real time on a Hausdorff space and a compact
set `K` mapped into itself at every time, the intersection `C` of the integer-time images of
`K` is compact, satisfies `φ s '' C = C` at every nonnegative real time, and attracts `K`
uniformly: every neighborhood of `C` contains the entire image of `K` at all large times.
No nonemptiness of `K` is required.

Sources: Arlot, Marmi and Papini, *Coupling the Yoccoz–Birkeland population model with price
dynamics*, §2, Theorem 2.1(3) and §4, proof of Theorem 4.10; general semiflow form derived here. -/
theorem compact_invariant_attracting_iInter_nat_image {X : Type*} [TopologicalSpace X] [T2Space X]
    (φ : Flow ℝ≥0 X) {K : Set X} (hK : IsCompact K) (htrap : IsInvariant φ K) :
    let C := ⋂ n : ℕ, φ (n : ℝ≥0) '' K
    IsCompact C ∧ (∀ s, φ s '' C = C) ∧
      ∀ U ∈ 𝓝ˢ C, ∀ᶠ s in atTop, φ s '' K ⊆ U := by
  let V (s : ℝ≥0) := φ s '' K
  have anti : Antitone V := by
    intro s t hst z hz
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨φ (t - s) x, htrap _ hx, ?_⟩
    rw [← φ.map_add, add_tsub_cancel_of_le hst]
  have compact (t : ℝ≥0) : IsCompact (V t) := hK.image (φ.continuous_toFun t)
  let W (n : ℕ) := V n
  have dec : Antitone W := fun _ _ h => anti (Nat.cast_le.mpr h)
  change IsCompact (⋂ n, W n) ∧ (∀ s, φ s '' (⋂ n, W n) = ⋂ n, W n) ∧ _
  refine ⟨(compact 0).of_isClosed_subset (isClosed_iInter fun n => (compact n).isClosed)
    (by simpa [W] using iInter_subset W 0), ?_, ?_⟩
  · intro s
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      refine mem_iInter.mpr fun n => ?_
      obtain ⟨x, hx, hxy⟩ := mem_iInter.mp hy n
      exact anti (le_add_self : (n : ℝ≥0) ≤ s + n)
        ⟨x, hx, by rw [φ.map_add, hxy]⟩
    · intro y hy
      let F (n : ℕ) := W n ∩ φ s ⁻¹' {y}
      have fiber (n : ℕ) : (F n).Nonempty := by
        obtain ⟨m, hm⟩ := exists_nat_ge (s + n)
        obtain ⟨x, hx, he⟩ := anti hm (mem_iInter.mp hy m)
        exact ⟨φ n x, ⟨x, hx, rfl⟩, by simpa only [mem_preimage, mem_singleton_iff,
          ← φ.map_add] using he⟩
      have cl (n : ℕ) : IsClosed (F n) :=
        (compact n).isClosed.inter (isClosed_singleton.preimage (φ.continuous_toFun s))
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
        (fun n => inter_subset_inter_right _ (dec (Nat.le_succ n))) fiber
        ((compact (0 : ℕ)).of_isClosed_subset (cl 0) inter_subset_left) cl
      exact ⟨z, mem_iInter.mpr fun n => (mem_iInter.mp hz n).1, (mem_iInter.mp hz 0).2⟩
  · intro U hU
    obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact dec.directed_ge (fun n => compact n) hU
    exact eventually_atTop.2 ⟨(n : ℝ≥0), fun _ h => (anti h).trans hn⟩

end Flow
