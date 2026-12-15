/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskAgreement

/-!
# Check endpoint separation for one original RF mask

The mask of an actual oriented edge must exclude its first endpoint and
include its second. Copy the physical indices into the two probe slots,
query both original mask bits, then clear the copies.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- **Check the original endpoint separation condition on TM2.** Empty probe slots 6 and 7
are used for private copies; the whole store is preserved on exit.

Source: derived here. -/
noncomputable def stackMaskBoundary (k : Fin 28 ↪ K) : Program K Bool :=
  bind (stackPreservedAdjacency (maskFirstAdjacencySlots.trans k)) fun adj =>
    bind (copy (k 4) (k 6) (k 19)) fun _ =>
      bind (copy (k 5) (k 7) (k 19)) fun _ =>
        bind (stackMaskPair (maskAgreementProbeSlots.trans k)) fun p =>
          bind (clear (k 6)) fun _ => bind (clear (k 7)) fun _ =>
            pure (if adj then !p.1 && p.2 else true)

/-- **A polynomial bound for one exact endpoint separation test.** Parameters are the vertex
count, mask and key table lengths, then the binary and unary lengths of the two indices.

Source: derived here. -/
def maskBoundaryCost (n masks keys a b u v : ℕ) : ℕ :=
  let M := maskAtCost n masks
  maskAdjacencyCost keys a b +
    (2 * u + 2 + (2 * v + 2 + (M + (M + 1) + (u + 1 + (v + 1 + 1)))))

/-- **Actual bounded run checking endpoint separation.** Nonedges pass without imposing a
condition. The answer on edges is stated using the original decoder and graph.

Source: derived here. -/
theorem stackMaskBoundary_run (k : Fin 28 ↪ K) (S : Store K) (t : TreeCode)
    (u v : Fin t.1.length) (raw : List Bool) (masks : List ℕ)
    (hraw : bitDecode (α := List ℕ) raw = some masks)
    (h0 : S (k 0) = encodeNat u.val) (h1 : S (k 1) = encodeNat v.val)
    (h4 : (S (k 4)).length = u.val) (h5 : (S (k 5)).length = v.val)
    (h6 : S (k 6) = []) (h7 : S (k 7) = [])
    (h8 : (S (k 8)).length = t.1.length) (h9 : (S (k 9)).length = t.1.length * t.1.length)
    (h10 : S (k 10) = raw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (h11 : S (k 11) = bitEncode (t.2.map undirectedEdgeKey))
    (he : ∀ i : Fin 28, 12 ≤ i.val → S (k i) = []) :
    Works (stackMaskBoundary k)
      (maskBoundaryCost t.1.length (S (k 10)).length (S (k 11)).length
        (S (k 0)).length (S (k 1)).length u.val v.val) S
      (some (rawMaskBoundary t masks u v, S)) := by
  let ka := maskFirstAdjacencySlots.trans k
  let km := maskAgreementProbeSlots.trans k
  let P := copy (k 4) (k 6) (k 19)
  let Q := copy (k 5) (k 7) (k 19)
  let M := stackMaskPair km
  let adj := decide ((graph t).Adj u v)
  let p := (audMask masks (u, v) u, audMask masks (u, v) v)
  let T := update S (k 6) (S (k 4))
  let U := update T (k 7) (S (k 5))
  let V := update U (k 6) []
  have hsa : ∀ i : Fin 12, 2 ≤ i.val → i ≠ 8 → 12 ≤ (maskFirstAdjacencySlots i).val := by decide
  have hsm : ∀ i : Fin 14, 7 ≤ i.val → 12 ≤ (maskAgreementProbeSlots i).val := by decide
  have hAdj := stackPreservedAdjacency_run ka S t u v h0 h1 h11 (fun i hi hn => he _ (hsa i hi hn))
  have hT {i : Fin 28} (hi : i ≠ 6) : T (k i) = S (k i) :=
    update_of_ne (k.injective.ne hi) _ _
  have hU {i : Fin 28} (hi : i ≠ 6) (hj : i ≠ 7) : U (k i) = S (k i) :=
    (update_of_ne (k.injective.ne hj) _ _).trans (hT hi)
  have h19 := he 19 (by decide)
  have hP : Works P (2 * u.val + 2) S (some ((), T)) := by
    have h := copy_run (k 4) (k 6) (k 19) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) S h19
    simpa only [h4, h6, List.append_nil] using h
  have hQ : Works Q (2 * v.val + 2) T (some ((), U)) := by
    have h := copy_run (k 5) (k 7) (k 19) (k.injective.ne (by decide))
      (k.injective.ne (by decide)) (k.injective.ne (by decide)) T ((hT (by decide)).trans h19)
    have hT5 : T (k 5) = S (k 5) := hT (by decide)
    have hT7 : T (k 7) = [] := (hT (by decide)).trans h7
    simpa only [hT5, hT7, h5, List.append_nil] using h
  have hU6 : U (k 6) = S (k 4) :=
    (update_of_ne (k.injective.ne (by decide : (6 : Fin 28) ≠ 7)) _ _).trans (update_self _ _ _)
  have hU7 : U (k 7) = S (k 5) := update_self _ _ _
  have hUV {i : Fin 28} (hi : 12 ≤ i.val) : U (k i) = [] := by
    have hi6 : i ≠ 6 := fun h => by subst i; exact (by decide : ¬ 12 ≤ (6 : Fin 28).val) hi
    have hi7 : i ≠ 7 := fun h => by subst i; exact (by decide : ¬ 12 ≤ (7 : Fin 28).val) hi
    exact (hU hi6 hi7).trans (he i hi)
  have hl {i : Fin 28} (h6 : i ≠ 6) (h7 : i ≠ 7) :
      (U (k i)).length = (S (k i)).length := congrArg List.length (hU h6 h7)
  have hMask := stackMaskPair_run km U u v u v raw masks hraw
    ((hl (by decide) (by decide)).trans h4) ((hl (by decide) (by decide)).trans h5)
    ((congrArg List.length hU6).trans h4) ((congrArg List.length hU7).trans h5)
    ((hl (by decide) (by decide)).trans h8) ((hl (by decide) (by decide)).trans h9)
    ((hU (by decide) (by decide)).trans h10) (fun i hi => hUV (hsm i hi))
  let C := maskAtCost t.1.length (S (k 10)).length
  let D := maskAtCost t.1.length (U (k 10)).length
  change Works M (D + (D + 1)) U (some (p, U)) at hMask
  have hD : D = C := by dsimp only [D, C]; rw [hl (i := 10) (by decide) (by decide)]
  rw [hD] at hMask
  have hV7 : V (k 7) = S (k 5) :=
    (update_of_ne (k.injective.ne (by decide : (7 : Fin 28) ≠ 6)) _ _).trans hU7
  have hStore : update V (k 7) [] = S := by
    funext j
    by_cases hx : j = k 6
    · subst j
      simp only [V, update_of_ne (k.injective.ne (by decide : (6 : Fin 28) ≠ 7)), update_self, h6]
    by_cases hy : j = k 7
    · subst j
      simp only [update_self, h7]
    simp only [T, U, V, update_of_ne hx, update_of_ne hy]
  have hClearL := clear_run (k 6) U
  rw [hU6, h4] at hClearL
  have hClearR := clear_run (k 7) V
  rw [hV7, h5, hStore] at hClearR
  let finish (adj : Bool) (p : Bool × Bool) : Program K Bool :=
    pure (if adj then !p.1 && p.2 else true)
  let cleanRight (adj : Bool) (p : Bool × Bool) := bind (clear (k 7)) fun _ => finish adj p
  let clean (adj : Bool) (p : Bool × Bool) := bind (clear (k 6)) fun _ => cleanRight adj p
  let readBoth (adj : Bool) := bind M (clean adj)
  let withV (adj : Bool) := bind Q fun _ => readBoth adj
  let withU (adj : Bool) := bind P fun _ => withV adj
  have hAnswer : (if adj then !p.1 && p.2 else true) = rawMaskBoundary t masks u v := by
    by_cases h : (graph t).Adj u v <;> simp [adj, p, rawMaskBoundary, h]
  have hEnd : Works (finish adj p) 1 S (some (rawMaskBoundary t masks u v, S)) := by
    rw [← hAnswer]
    exact pure_run (if adj then !p.1 && p.2 else true) S
  exact bind_some (q := withU) hAdj
    (bind_some (q := fun _ : Unit => withV adj) hP
      (bind_some (q := fun _ : Unit => readBoth adj) hQ
        (bind_some (q := clean adj) hMask
          (bind_some (q := fun _ : Unit => cleanRight adj p) hClearL
            (bind_some (q := fun _ : Unit => finish adj p) hClearR hEnd)))))

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
