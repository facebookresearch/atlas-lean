/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.OfflinePacking

/-!
# Certificates and the secondary open-load objective

Check a proposed assignment on the original item occurrences independently of the
optimization. The secondary coordinate has a useful global meaning: among packings
with the minimum count, no bin with smaller load can be made the open bin. A rejected
instance has an offending original position which individually exceeds capacity.
-/

public section
namespace Cslib.Algorithms.Lean.OfflinePacking
open Finset OpenBinScore Online.BinPacking

-- It certifies feasibility and the reported count, not optimality on its own.
/-- **Independently verify a proposed occupied-bin count and original-ID assignment.**
`verify items C k bs` is true exactly when `Packs items.get C univ bs` and `bs` has `k` bins.

Source: direct verifier for the reconstructed witness here. -/
def verify (items : List ℕ) (C k : ℕ) (bs : Bins (Fin items.length)) : Bool :=
  @decide (Packs items.get C univ bs ∧ bs.length = k) (by unfold Packs; infer_instance)

-- Equal-sized items cannot impersonate each other in a verification of indices.
/-- **The verifier is equivalent to the literal original-occurrence packing conditions.**
`verify items C k bs` holds exactly when `Packs items.get C univ bs` and `bs` has `k` bins.

Source: exact specification of `verify`. -/
theorem verify_iff {items : List ℕ} {C k bs} : verify items C k bs ↔
    Packs items.get C univ bs ∧ bs.length = k := by simp [verify]

/-- **Identify the first individually oversized item.** `oversized items C` is `some i` for the
least index `i` with `C < items[i]`, and `none` when every item is at most `C`.

Source: feasibility obstruction for nonnegative single-capacity packing. -/
@[expose] def oversized (items : List ℕ) (C : ℕ) := items.findIdx? (fun a => C < a)

-- Failure is impossible merely because the remaining items are awkward to group: sufficiently many
-- bins always suffice when every occurrence fits.
/-- **A failure has an oversized ID and it is the earliest such ID.** `oversized items C = none`
exactly when `solve items C` is `some`, and `oversized items C = some i` exactly when `i` is a
position with `C < items[i]` and every earlier item is at most `C`.

Source: exact acceptance of the solver and `List.findIdx?` correctness. -/
theorem oversized_spec (items : List ℕ) (C : ℕ) :
    (oversized items C = none ↔ (solve items C).isSome) ∧
    ∀ i, oversized items C = some i ↔ ∃ h : i < items.length, C < items[i] ∧
      ∀ j (lt : j < i), items[j]'(lt.trans h) ≤ C := by
  rw [(solve_spec items C).1]
  simp [oversized,List.findIdx?_eq_none_iff,List.findIdx?_eq_some_iff_getElem]

-- The competing bins may be reordered freely; the count objective always takes precedence over this
-- refinement.
/-- **The actual selected witness minimizes the load of its open bin among equally short
occupied-bin witnesses.** If `solve items C = some (k, bs)` and `ds` has `k` bins with
`Packs items.get C univ ds`, then `active items.get bs ≤ active items.get ds`.

Source: lexicographic optimality of the final subset layer proved here. -/
theorem active_minimum {items : List ℕ} {C k bs} (ret : solve items C = some (k, bs))
    {ds} (ok : Packs items.get C univ ds) (size : ds.length = k) :
    active items.get bs ≤ active items.get ds := by
  have fit := (solve_spec items C).1.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩)
  rw [solve,ite_eq_left fit] at ret; cases ret
  let U : Finset (Fin items.length) := univ
  have best := layer_best items.get C U items.length U (by rfl) (by simp [U])
    (fun i _ => fit _ (List.get_mem ..))
  have key := (key_le_iff (active_le best.1) (active_le ok)).mp (best.2 ds ok)
  rcases key with lt|⟨_,le⟩
  · exact (lt.ne size.symm).elim
  · exact le

end Cslib.Algorithms.Lean.OfflinePacking
