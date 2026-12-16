/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsCoverBudget
public import Domains.Biology.Phylogenetics.RobinsonFouldsMarkerSoundness
public import Domains.Biology.Phylogenetics.RobinsonFouldsMulTreeCertificate

/-!
# Correctness of the unit-marker reduction on bitstrings

For an indexed family of three-element sets, the two ordinary tree codes and
the nonnegative budget are encoded with exactly the original RF encoding.
The construction is correct in both directions. Constant instances handle
the empty positive case and rejecting branches of a bitstring emitter.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker

open MetaMathlibExt BitstringEncoding

/-- **Encode the tree construction and budget.** It uses the ordinary tree and signed-threshold
encoding, with a nonnegative magnitude chosen to distinguish the two cover cases.

Source: derived here. -/
def markerInput {n m : ℕ} (q : ℕ) (triple : Fin m → Fin 3 → Fin n) : Instance :=
  (unitMarkerTree triple false, unitMarkerTree triple true, (false, 2 * (2 * (3 * m - n) + q)))

private theorem mulTreeRFDec_encode_iff (i : Instance) (h₀ : WellFormed i.1)
    (h₁ : WellFormed i.2.1) : mulTreeRFDec (bitEncode i) ↔
    DistanceAtMost i.1 i.2.1 (threshold i) := by
  classical
  simp only [mulTreeRFDec, bitDecode_bitEncode, decide_eq_true_eq]
  constructor
  · exact fun h => h.2.2.2
  · intro h
    obtain ⟨e, he, hd⟩ := h
    exact ⟨h₀, h₁, he.matchingMultiplicities, e, he, hd⟩

/-- **Correctness of the positive indexed reduction.** The exact bitstring language accepts
precisely when some `q` indexed triples cover each element exactly once. Duplicate slots need
not be removed, because the cover counts selected indices.

Source: derived here. -/
theorem mulTreeRFDec_markerInput_iff {n m q : ℕ} (triple : Fin m → Fin 3 → Fin n)
    (htriple : ∀ j, Function.Injective (triple j)) (hn : n = 3 * q) (hmin : 3 ≤ n)
    (hs : n ≤ 3 * m) : mulTreeRFDec (bitEncode (markerInput q triple)) ↔
      ∃ B : Finset (Fin m), B.card = q ∧
        ∀ x : Fin n, ∃! j, j ∈ B ∧ ∃ k, triple j k = x := by
  rw [mulTreeRFDec_encode_iff (markerInput q triple)
    (unitMarkerTree_wellFormed triple false) (unitMarkerTree_wellFormed triple true)]
  change DistanceAtMost (unitMarkerTree triple false) (unitMarkerTree triple true)
    ((2 * (2 * (3 * m - n) + q) : ℕ) : ℤ) ↔ _
  constructor
  · exact exactCover_of_markerDistance triple htriple hn hmin hs
  · rintro ⟨B, hB, hcover⟩
    have hex (x : Fin n) : ∃ p : Fin m × Fin 3, p.1 ∈ B ∧ triple p.1 p.2 = x := by
      obtain ⟨j, ⟨hj, k, hk⟩, _⟩ := hcover x
      exact ⟨(j, k), hj, hk⟩
    choose pick hpick using hex
    exact markerDistance_of_cover triple pick (fun x => (hpick x).2) B
      (fun x => (hpick x).1) hB hmin hs

/-- **The only triple on the three-element constant instance.**

Source: derived here. -/
def oneTriple (_ : Fin 1) (i : Fin 3) : Fin 3 := i

/-- **A constant accepting RF word.** One triple covers its three elements.

Source: derived here. -/
def markerYes : List Bool := bitEncode (markerInput 1 oneTriple)

/-- **The constant accepting word belongs to the original RF language.**

Source: derived here. -/
theorem markerYes_accepts : mulTreeRFDec markerYes := by
  refine (mulTreeRFDec_markerInput_iff (q := 1) oneTriple
    (fun _ => Function.injective_id) rfl (by decide) (by decide)).mpr ?_
  refine ⟨{0}, by decide, fun x => ⟨0, ⟨by simp, x, rfl⟩, ?_⟩⟩
  intro y _
  exact Subsingleton.elim y 0

/-- **A constant rejecting RF word.** The same two trees have a strictly negative threshold.

Source: derived here. -/
def markerNo : List Bool := bitEncode
  (α := Instance) (unitMarkerTree oneTriple false, unitMarkerTree oneTriple true, (true, 1))

/-- **The constant rejecting word is outside the original RF language.**

Source: derived here. -/
theorem markerNo_rejects : ¬mulTreeRFDec markerNo := by
  unfold markerNo
  rw [mulTreeRFDec_encode_iff _
    (unitMarkerTree_wellFormed oneTriple false) (unitMarkerTree_wellFormed oneTriple true)]
  rintro ⟨e, _, he⟩
  change (ordinaryRF _ _ _ (fun l => (e l).val) : ℤ) ≤ -1 at he
  omega

end WantedExt.Biology.RobinsonFouldsMulTreesWanted.UnitMarker
