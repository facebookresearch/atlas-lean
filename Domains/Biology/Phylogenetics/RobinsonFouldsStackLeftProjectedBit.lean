/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskAt
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackLeafDegree
public import Mathlib.Data.Fin.VecNotation

/-!
# Emit a projected RF mask bit only for a source leaf

An original source vertex contributes one decoded bit if it is a leaf and
no bit otherwise. Each bit is prepended. Using the same source order for
both trees permits comparing the resulting reversed words exactly.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Prepend a projected bit only if the source-vertex test passes.** The bit query
need not be run or defined on a nonleaf.

Source: derived here. -/
noncomputable def stackGuardedBit (leaf query : Program K Bool) (out : K) : Program K Unit :=
  bind leaf fun take => if take then bind query (fun bit => pushWord out [bit]) else pure ()

/-- **Actual conditional bit emission without changing any other stack.**

Source: derived here. -/
theorem stackGuardedBit_run (leaf query : Program K Bool) (out : K) (S : Store K)
    (take bit : Bool) (A B : ℕ) (hLeaf : Works leaf A S (some (take, S)))
    (hBit : take = true → Works query B S (some (bit, S))) :
    Works (stackGuardedBit leaf query out) (A + (B + 1)) S
      (some ((), if take then update S out (bit :: S out) else S)) := by
  let cont (b : Bool) : Program K Unit :=
    if b then bind query (fun p => pushWord out [p]) else pure ()
  cases take with
  | false =>
    exact (bind_some (q := cont) hLeaf (pure_run () S)).mono (by omega)
  | true =>
    have hp : Works (pushWord out [bit]) 1 S (some ((), update S out (bit :: S out))) := by
      simpa only [List.length_singleton, List.cons_append, List.nil_append] using
        pushWord_run out [bit] S
    exact bind_some (q := cont) hLeaf (bind_some (q := fun p => pushWord out [p]) (hBit rfl) hp)

-- Source vertex classification and mask addressing reuse the same scratch.
def leftProjectedDegreeSlots : Fin 7 ↪ Fin 16 := ⟨![6, 7, 9, 10, 11, 12, 13], by decide⟩

def leftProjectedMaskSlots : Fin 13 ↪ Fin 16 :=
  ⟨![0, 1, 2, 3, 4, 9, 10, 11, 5, 12, 13, 14, 15], by decide⟩

/-- **Emit one source leaf's original left-tree mask bit at its own vertex index.**

Source: derived here. -/
noncomputable def stackProjectLeftBit (k : Fin 16 ↪ K) : Program K Unit :=
  stackGuardedBit (stackFramedOnce (leftProjectedDegreeSlots.trans k))
    (stackMaskAt (leftProjectedMaskSlots.trans k)) (k 8)

/-- **Actual bounded one-vertex projection on the original left-tree mask.** No leaf other
than a vertex of degree one contributes a bit.

Source: derived here. -/
theorem stackProjectLeftBit_run (k : Fin 16 ↪ K) (S : Store K) (t : TreeCode)
    (ht : SimpleEdgeList t) (u v w : Fin t.1.length) (raw : List Bool) (masks : List ℕ)
    (hr : bitDecode (α := List ℕ) raw = some masks)
    (h0 : (S (k 0)).length = u.val) (h1 : (S (k 1)).length = v.val)
    (h2 : (S (k 2)).length = w.val) (h3 : (S (k 3)).length = t.1.length)
    (h4 : (S (k 4)).length = t.1.length * t.1.length)
    (h5 : S (k 5) = raw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (h6 : S (k 6) = bitEncode (t.2.map Prod.fst ++ t.2.map Prod.snd))
    (h7 : S (k 7) = encodeNat w.val) (he : ∀ i : Fin 16, 9 ≤ i.val → S (k i) = []) :
    Works (stackProjectLeftBit k)
      (stackFramedOnceCost (S (k 6)).length (S (k 7)).length +
        (maskAtCost t.1.length (S (k 5)).length + 1)) S
      (some ((), if (graph t).degree w = 1 then
        update S (k 8) (audMask masks (u, v) w :: S (k 8)) else S)) := by
  let a := leftProjectedDegreeSlots.trans k
  let b := leftProjectedMaskSlots.trans k
  have ha : ∀ i : Fin 7, 2 ≤ i.val → 9 ≤ (leftProjectedDegreeSlots i).val := by decide
  have hb : ∀ i : Fin 13, 5 ≤ i.val → i ≠ 8 → 9 ≤ (leftProjectedMaskSlots i).val := by decide
  have hD := stackLeafDegree_run a S t ht w h6 h7 (fun i hi => he _ (ha i hi))
  have hM := stackMaskAt_run b S u v w raw masks hr h0 h1 h2 h3 h4 h5
    (fun i hi hn => he _ (hb i hi hn))
  have h := stackGuardedBit_run _ _ (k 8) S _ _ _ _ hD (fun _ => hM)
  change Works (stackProjectLeftBit k)
    (stackFramedOnceCost (S (k 6)).length (S (k 7)).length +
      (maskAtCost t.1.length (S (k 5)).length + 1)) S
    (some ((), if decide ((graph t).degree w = 1) then
      update S (k 8) (audMask masks (u, v) w :: S (k 8)) else S)) at h
  simpa only [decide_eq_true_eq] using h

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
