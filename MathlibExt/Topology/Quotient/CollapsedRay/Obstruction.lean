/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.CollapsedRay.Sequences
import Mathlib.Tactic

/-!
# The countability obstruction at the collapsed ray
-/

public noncomputable section
open Set Filter Metric Complex Topology
namespace Topology.CollapsedPlaneRay

/-- **Disk with one boundary point.** The open unit disk together with the point $i$. -/
@[expose]
def candidate : Set ℂ := ball 0 1 ∪ {I}

lemma vertical_into {U : Set (Quotient (identify ray))} (hU : U ∈ 𝓝 tip) (x : ℝ) :
    ∃ p : half, p.val.re = x ∧ 0 < p.val.im ∧ point p ∈ U := by
  obtain ⟨f, pos, sub⟩ := collar_basis.mem_iff.mp hU
  let p : half := ⟨⟨x,f x / 2⟩,(half_pos (pos x)).le⟩
  exact ⟨p,rfl,half_pos (pos x), sub ((mem_collar pos p).mpr (half_lt_self (pos x)))⟩

lemma uncountable_character : ¬ (𝓝 tip).IsCountablyGenerated := by
  intro gen; obtain ⟨B,hB⟩ := (𝓝 tip).exists_antitone_basis
  choose p hx hi mem using fun n : ℕ => vertical_into (hB.mem n) (n : ℝ)
  have conv : Tendsto (point ∘ p) atTop (𝓝 tip) := hB.tendsto mem
  obtain ⟨R,hR⟩ := ((sequence_iff p hi).mp conv).2
  obtain ⟨n,hn⟩ := exists_nat_gt R
  exact hn.not_ge (by simpa [hx] using hR n)

/-- **The plane with a closed ray collapsed is not the open disk plus one boundary point.**
There is no homeomorphism from the quotient of the complex plane by its nonnegative real ray
to the open unit disk together with the point $i$, given the Euclidean subspace topology.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §22, Problem 22.7, printed p. 120,
asks whether these spaces are homeomorphic. -/
theorem not_homeomorphic : IsEmpty (Quotient (identify ray) ≃ₜ candidate) := by
  constructor; intro e
  have cnt : (𝓝 (e tip)).IsCountablyGenerated := inferInstance
  apply uncountable_character
  rw [← e.symm_apply_apply tip, ← e.symm.map_nhds_eq]; infer_instance

end Topology.CollapsedPlaneRay
