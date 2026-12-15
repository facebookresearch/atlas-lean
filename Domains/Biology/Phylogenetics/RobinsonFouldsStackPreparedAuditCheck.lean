/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackPreparedShape
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackPreparedMasks
import Mathlib.Tactic.GCongr

/-!
# Check all conditions in the original prepared tree audit

First check the rank, parent and edge-count shape conditions. The side
validator uses workspace disjoint from the three live scan slots, and
checks the original oriented edge-side family. The combination is exactly
`TreeAudit.Valid` on the original raw decoder's defaults.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Check both original prepared tree-audit conditions.**

Source: derived here. -/
noncomputable def stackCheckPreparedAudit (shape : Fin 35 ↪ K) (masks : Fin 36 ↪ K) :
    Program K Unit := bind (stackPreparedShape shape) fun _ => stackPreparedMasks masks

-- The uniform time bound of the prepared shape stage.
def preparedShapeCost (B : ℕ) : ℕ := (B + 1) * (2 * B + 4) + 16 * B + 18 +
  ((B + 1) * (rawRankRowCost B + 2 * B + 6) + 1)

-- The assumption that side queries never use the rank scan's three changed slots.
def AuditWorkspacesDisjoint (shape : Fin 35 ↪ K) (masks : Fin 36 ↪ K) : Prop :=
  ∀ i : Fin 36, masks i ≠ shape 33 ∧ masks i ≠ shape 18 ∧ masks i ≠ shape 22

/-- **The exact original interpretation of one prepared audit.**

Source: derived here. -/
def decodedPreparedAudit (t : TreeCode) (root : Fin t.1.length)
    (ranks parents masks : List ℕ) : TreeAudit t :=
  ⟨root, fun v => ranks.getD v.val 0, audParent root parents, audMask masks⟩

open Classical in
/-- **Actual bounded check of `TreeAudit.Valid` on the prepared fields.** The code operates
on the original edge list and exact decoded root, ranks, parents and masks.

Source: derived here. -/
theorem stackCheckPreparedAudit_run (shape : Fin 35 ↪ K) (m : Fin 36 ↪ K) (S : Store K)
    (t : TreeCode) (hSimple : SimpleEdgeList t) (root : Fin t.1.length)
    (ranks parents masks : List ℕ) (rawRank rawParent rawMasks : List Bool) (B : ℕ)
    (hr : bitDecode (α := List ℕ) rawRank = some ranks)
    (hp : bitDecode (α := List ℕ) rawParent = some parents)
    (hm : bitDecode (α := List ℕ) rawMasks = some masks)
    (hd : AuditWorkspacesDisjoint shape m)
    (h6 : S (shape 6) = bitEncode (t.2.map undirectedEdgeKey))
    (h11 : S (shape 11) = encodeNat t.1.length) (h12 : S (shape 12) = encodeNat root.val)
    (h18 : S (shape 18) = []) (h20 : (S (shape 20)).length = t.1.length)
    (h21 : S (shape 21) = rawParent ++ List.replicate t.1.length false) (h22 : S (shape 22) = [])
    (h32 : S (shape 32) = rawRank ++ List.replicate t.1.length false)
    (h33 : (S (shape 33)).length = t.1.length) (h34 : S (shape 34) = [])
    (he : ∀ i, i ∉ rawRankRowInputs → S (rankRowScanStacks shape i) = [])
    (hB : ∀ i, (S (shape i)).length ≤ B)
    (hm8 : (S (m 8)).length = t.1.length) (hm9 : (S (m 9)).length = t.1.length * t.1.length)
    (hm10 : S (m 10) = rawMasks ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (hm11 : S (m 11) = bitEncode (t.2.map undirectedEdgeKey))
    (hme : ∀ i : Fin 36, i.val < 8 ∨ 12 ≤ i.val → S (m i) = []) :
    Works (stackCheckPreparedAudit shape m)
      (preparedShapeCost B + preparedMasksCost t.1.length (S (m 10)).length (S (m 11)).length) S
      (if (decodedPreparedAudit t root ranks parents masks).Valid then
        some ((), counterStore (rankScanCounterStacks shape) S 0 t.1.length) else none) := by
  let a := decodedPreparedAudit t root ranks parents masks
  let T := counterStore (rankScanCounterStacks shape) S 0 t.1.length
  let P := stackPreparedShape shape
  let Q := stackPreparedMasks m
  let qCost := preparedMasksCost t.1.length (S (m 10)).length (S (m 11)).length
  let H := IsTreeShape t root (fun v => ranks.getD v.val 0) (audParent root parents)
  let E := ∀ e : Fin t.1.length × Fin t.1.length, (graph t).Adj e.1 e.2 →
    EdgeSide (graph t) e.1 e.2 {v | audMask masks e v = true}
  have hP : Works P (preparedShapeCost B) S (if H then some ((), T) else none) :=
    stackPreparedShape_run shape S t hSimple root ranks parents rawRank rawParent B hr hp
      h6 h11 h12 h18 h20 h21 h22 h32 h33 h34 he hB
  have hKeep (i : Fin 36) : T (m i) = S (m i) := by
    obtain ⟨h₃₃, h₁₈, h₂₂⟩ := hd i
    change (update (setTwo S (shape 33) (shape 18) ((S (shape 33)).drop t.1.length)
      (encodeNat (0 + t.1.length))) (shape 22) (List.replicate t.1.length true ++ S (shape 22)))
        (m i) = _
    simp only [setTwo, update_of_ne h₃₃, update_of_ne h₁₈, update_of_ne h₂₂]
  have hq := stackPreparedMasks_run m T t rawMasks masks hm
    ((congrArg List.length (hKeep 8)).trans hm8) ((congrArg List.length (hKeep 9)).trans hm9)
    ((hKeep 10).trans hm10) ((hKeep 11).trans hm11) (fun i hi => (hKeep i).trans (hme i hi))
  have hQ : Works Q qCost T (if E then some ((), T) else none) := by
    change Works Q (preparedMasksCost t.1.length (T (m 10)).length (T (m 11)).length) T
      (if E then some ((), T) else none) at hq
    rwa [hKeep 10, hKeep 11] at hq
  have hSpec : a.Valid ↔ H ∧ E := Iff.rfl
  change Works (bind P (fun _ => Q)) (preparedShapeCost B + qCost) S
    (if a.Valid then some ((), T) else none)
  by_cases hYes : H
  · rw [ite_eq_left hYes] at hP
    have heq : a.Valid ↔ E := hSpec.trans (and_iff_right hYes)
    simpa only [heq] using bind_some (q := fun _ : Unit => Q) hP hQ
  · rw [ite_eq_right hYes] at hP
    have hn : ¬ a.Valid := fun H' => hYes (hSpec.mp H').1
    rw [ite_eq_right hn]
    exact (bind_none (q := fun _ : Unit => Q) hP).mono (Nat.le_add_right _ _)

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
