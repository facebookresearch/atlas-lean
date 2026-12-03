/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Foundations.Data.OmegaSequence.Topology

/-!
# Infinite words spelled by finite blocks

The labels on a tape of a Büchi transducer are finite words and may be empty.
An infinite path need not spell an infinite word on that tape. In contrast to
flattening a stream of nonempty lists, the relevant condition here is unbounded
*total* output, not positive output at each step.

Source: O. Finkel, “Three applications to rational relations of the high undecidability
of the infinite Post correspondence problem in a regular ω-language”, Definition 4.1,
<https://arxiv.org/abs/1107.5886v1>.
-/

@[expose] public section

namespace Cslib.ωSequence

/-- Finite blocks along an infinite path spell `word` if each concatenated prefix agrees
with `word` and the lengths of these prefixes are unbounded. -/
def Spells {α : Type*} (blocks : ωSequence (List α)) (word : ωSequence α) : Prop :=
  (∀ n, (blocks.take n).flatten = word.take (blocks.take n).flatten.length) ∧
    ∀ k, ∃ n, k ≤ (blocks.take n).flatten.length

/-- Productive blocks determine a unique infinite word: to compare prefixes of length `k`,
choose a finite concatenation which has already spelled at least `k` letters. -/
theorem Spells.eq_of_spells {α : Type*} {b : ωSequence (List α)} {x y : ωSequence α}
    (hx : b.Spells x) (hy : b.Spells y) : x = y := by
  apply take_theorem
  intro k
  obtain ⟨n, hn⟩ := hx.2 k
  have he := congrArg (List.take k) ((hx.1 n).symm.trans (hy.1 n))
  simpa only [take_take, Nat.min_eq_right hn] using he

/-- A tape that never emits a letter cannot spell any infinite word. -/
theorem not_spells_empty {α : Type*} (word : ωSequence α) :
    ¬ (const ([] : List α)).Spells word := by
  intro h
  obtain ⟨n, hn⟩ := h.2 1
  have empty : ∀ m, ((const ([] : List α)).take m).flatten = [] := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simpa [take_succ', const] using ih
  simp [empty] at hn

open Filter Set Topology

/-- A strict prefix-metric ball of radius `2⁻ⁿ` fixes `n + 1`, not just `n`, letters.
The distance is Mathlib's `PiNat.dist` on the underlying streams. -/
theorem mem_cylinder_succ_iff_dist_lt {α : Type*} (x y : ωSequence α) (n : ℕ) :
    y ∈ x.cylinder (n + 1) ↔
      (@PiNat.dist (fun _ : ℕ => α)).dist y.get x.get < (1 / 2 : ℝ) ^ n := by
  constructor
  · intro h
    have hf : y.get ∈ PiNat.cylinder x.get (n + 1) := by
      rw [PiNat.mem_cylinder_iff]
      rw [cylinder_def] at h
      exact fun i hi => h i hi
    apply (PiNat.mem_cylinder_iff_dist_le.mp hf).trans_lt
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (by positivity) (by norm_num)
  · intro h
    rw [cylinder_def]
    exact fun i hi => PiNat.apply_eq_of_dist_lt h (Nat.le_of_lt_succ hi)

private theorem nhdsBasis_cylinder {α : Type*} (x : ωSequence α) :
    (𝓝 x).HasBasis (fun _ : ℕ => True) (x.cylinder ·) := by
  constructor
  intro s
  constructor
  · intro hs
    obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
    obtain ⟨y, k, hxy, hsub⟩ := nhds_cylinders hxu hu
    refine ⟨k, trivial, fun z hz => hus (hsub ?_)⟩
    rw [cylinder_def] at hz hxy ⊢
    exact fun i hi => (hz i hi).trans (hxy i hi)
  · rintro ⟨k, _, h⟩
    exact mem_of_superset ((isOpen_cylinder x k).mem_nhds (by simp [cylinder_def])) h

/-- Relative continuity in the prefix topology. To force any prescribed output prefix at
`x`, a sufficiently long common input prefix suffices among points of the domain alone.
In the prefix metric a strict ball of radius `2⁻ⁿ` fixes the first `n + 1` letters. -/
theorem continuousAt_subtype_iff_prefix {α β : Type*} {s : Set (ωSequence α)}
    (f : s → ωSequence β) (x : s) : ContinuousAt f x ↔
      ∀ n : ℕ, ∃ k : ℕ, ∀ y : s, y.val ∈ x.val.cylinder k → f y ∈ (f x).cylinder n := by
  have h : (𝓝 x).HasBasis (fun _ : ℕ => True) (fun k => Subtype.val ⁻¹' x.val.cylinder k) := by
    rw [nhds_subtype]
    exact (nhdsBasis_cylinder x.val).comap Subtype.val
  simpa only [ContinuousAt, true_implies, true_and, Set.mem_preimage] using
    h.tendsto_iff (nhdsBasis_cylinder (f x)) (f := f)

end Cslib.ωSequence
