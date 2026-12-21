/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import CSLibExt.Complexity.NPComplete.PartialDigestSupersetDefs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Algebra.Order.Group.Int

/-!
# Residual distance spectra on the integer line

Keep the distinct pairs of endpoints until after subtracting the known pairs. Mapping
the remaining pairs to their integer gaps then preserves multiplicities, even if the
same numerical gap already occurred among the known coordinates.
-/

@[expose] public section
namespace Int.Turnpike
open Finset MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

/-- **All endpoint pairs, smaller coordinate first.** Each pair of distinct points is
represented exactly once and no diagonal pair contributes a zero distance.

Source: ordered-pair representation for the turnpike problem, developed here. -/
def pairs (P : Finset ℤ) := (P ×ˢ P).filter (fun e => e.1 < e.2)

private theorem inPairs {P : Finset ℤ} {a b : ℤ} : (a,b) ∈ pairs P ↔ a ∈ P ∧ b ∈ P ∧ a < b := by
  simp [pairs,and_assoc]

private theorem monoPairs {S P : Finset ℤ} (sub : S ⊆ P) : pairs S ⊆ pairs P := by
  rintro ⟨a,b⟩ m; obtain ⟨ha,hb,lt⟩ := inPairs.mp m; exact inPairs.mpr ⟨sub ha,sub hb,lt⟩

/-- **The distance multiset through endpoint pairs.** The existing `distances P` maps each
pair of `pairs P` to its gap, so it is a multiset of strictly positive gaps, one per pair.

Source: unfolding of `PartialDigestSuperset.distances`, proved here. -/
theorem distances_eq_map_pairs (P : Finset ℤ) :
    distances P = (pairs P).val.map (fun e => (e.2-e.1).toNat) := rfl

/-- **Unaccounted gap occurrences of a potential completion.** Remove the endpoint
pairs already internal to `S` before measuring the remaining pairs of `P`.

Source: residual-multiset formulation developed here. -/
def pending (P S : Finset ℤ) : Multiset ℕ :=
  ((pairs P) \ (pairs S)).val.map (fun e => (e.2-e.1).toNat)

/-- **What is left after charging the placed pairs.** The unaccounted occurrences plus
the placed spectrum give the entire spectrum of a completion, as multisets.

Source: multiset accounting proved here. -/
theorem pending_add {S P : Finset ℤ} (sub : S ⊆ P) : pending P S + distances S = distances P := by
  unfold pending; rw [distances_eq_map_pairs,distances_eq_map_pairs,← Multiset.map_add]; congr 1
  rw [Finset.sdiff_val]; exact tsub_add_cancel_of_le (Finset.val_le_iff.mpr (monoPairs sub))

/-- **Identify a remaining occurrence by actual endpoints.** At least one endpoint
has not been placed. The same gap value can still also occur between two placed points.

Source: witness form of the residual accounting proved here. -/
theorem mem_pending {P S : Finset ℤ} {r : ℕ} : r ∈ pending P S ↔
    ∃ a ∈ P, ∃ b ∈ P, a < b ∧ (a ∉ S ∨ b ∉ S) ∧ (b-a).toNat = r := by
  constructor
  · intro h; obtain ⟨⟨a,b⟩,m,rfl⟩ := Multiset.mem_map.mp h
    obtain ⟨yes,no⟩ := mem_sdiff.mp m; obtain ⟨ha,hb,lt⟩ := inPairs.mp yes
    exact ⟨a,ha,b,hb,lt,by by_contra! both; exact no (inPairs.mpr ⟨both.1,both.2,lt⟩),rfl⟩
  · rintro ⟨a,ha,b,hb,lt,missing,rfl⟩
    refine Multiset.mem_map.mpr ⟨(a,b),mem_sdiff.mpr ⟨inPairs.mpr ⟨ha,hb,lt⟩,?_⟩,rfl⟩
    intro m; obtain ⟨ma,mb,_⟩ := inPairs.mp m; rcases missing with no|no <;> contradiction

/-- **The largest residual distance leaves only two possible next coordinates.** Suppose
`P` lies between the two placed endpoints `0` and `W`, and `r` is a largest remaining
gap. Then either `r` or `W-r` is a point of `P` not in `S`. The alternatives need not be
distinct, and they need not determine a unique completion.

Source: endpoint-branching lemma for the exact integer turnpike problem, proved here. -/
theorem largest_pending {S P : Finset ℤ} {W : ℤ} (sub : S ⊆ P) (left : 0 ∈ S) (right : W ∈ S)
    (bounds : ∀ p ∈ P, 0 ≤ p ∧ p ≤ W) {r : ℕ} (mem : r ∈ pending P S)
    (largest : ∀ d ∈ pending P S, d ≤ r) :
    ((r : ℤ) ∈ P ∧ (r : ℤ) ∉ S) ∨ (W-r ∈ P ∧ W-r ∉ S) := by
  obtain ⟨a,ha,b,hb,lt,missing,dist⟩ := mem_pending.mp mem
  have ba := bounds a ha; have bb := bounds b hb
  rcases missing with na|nb
  · have before : a < W := by omega
    have seen : (W-a).toNat ∈ pending P S := mem_pending.mpr ⟨a,ha,W,sub right,before,.inl na,rfl⟩
    have le := largest _ seen; have eq : W-r = a := by omega
    exact .inr (eq ▸ And.intro ha na)
  · have after : 0 < b := by omega
    have seen : (b-0).toNat ∈ pending P S := mem_pending.mpr ⟨0,sub left,b,hb,after,.inr nb,rfl⟩
    have le := largest _ seen; have eq : (r : ℤ) = b := by omega
    exact .inl (eq ▸ And.intro hb nb)

end Int.Turnpike
