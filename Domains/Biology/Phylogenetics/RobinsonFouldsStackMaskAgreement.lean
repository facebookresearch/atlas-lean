/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.RobinsonFouldsMaskRows
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackMaskPair
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackPreservedAdjacency
public import Domains.Biology.Phylogenetics.RobinsonFouldsStackSameEdge

/-!
# Check agreement across one other edge on TM2

A row uses canonical binary and physical unary indices for four vertices.
It checks both adjacencies, undirected equality, and the mask entries at
both probe vertices. Only two distinct edges impose agreement.
-/

@[expose] public section

namespace WantedExt.Biology.RobinsonFouldsMulTreesWanted

open Function Computability MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.StackWords
open Cslib.Complexity.PolynomialEncoding.StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The two adjacency tests reuse slots 19–27, with the canonical key table at slot 11.
def maskFirstAdjacencySlots : Fin 12 ↪ Fin 28 :=
  ⟨![0, 1, 19, 20, 21, 22, 23, 24, 11, 25, 26, 27], by decide⟩

def maskSecondAdjacencySlots : Fin 12 ↪ Fin 28 :=
  ⟨![2, 3, 19, 20, 21, 22, 23, 24, 11, 25, 26, 27], by decide⟩

-- Undirected equality uses the four canonical vertices and two emptied adjacency slots.
def maskEqualitySlots : Fin 6 ↪ Fin 28 := ⟨![0, 1, 2, 3, 19, 20], by decide⟩

-- Mask queries use the unary vertices, the physical sizes, and seven empty slots.
def maskAgreementProbeSlots : Fin 14 ↪ Fin 28 :=
  ⟨![4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18], by decide⟩

/-- **Check one local agreement condition for the original RF mask.** All indices, the
canonical key table, and the padded raw mask table are preserved.

Source: derived here. -/
noncomputable def stackMaskAgreement (k : Fin 28 ↪ K) : Program K Bool :=
  bind (stackPreservedAdjacency (maskFirstAdjacencySlots.trans k)) fun uv =>
    bind (stackPreservedAdjacency (maskSecondAdjacencySlots.trans k)) fun ab =>
      bind (stackSameEdge (maskEqualitySlots.trans k)) fun same =>
        bind (stackMaskPair (maskAgreementProbeSlots.trans k)) fun p =>
          pure (if uv && ab && !same then p.1 == p.2 else true)

-- The exact polynomial bound used by two indexed preserved adjacency queries.
def maskAdjacencyCost (L a b : ℕ) : ℕ :=
  let N := a + b
  (2 * a + 2) + ((2 * b + 2) + ((L + 1) * (2 * L + 6 * N + 11) + 3 * L + 12 * N + 24))

/-- **A polynomial bound for the actual mask agreement row.** Parameters are the vertex
count, mask and key table lengths, and canonical bit lengths of the four vertex indices.

Source: derived here. -/
def maskAgreementCost (n masks keys a b c d : ℕ) : ℕ :=
  let A := maskAdjacencyCost keys a b
  let B := maskAdjacencyCost keys c d
  let U := 3 * a + 3
  let V := 3 * b + 3
  let E := U + (V + (U + (V + 1)))
  let M := maskAtCost n masks
  A + (B + (E + (M + (M + 1) + 1)))

/-- **Actual bounded run for the original mask agreement condition.** Every answer leaves
the initial store unchanged, so the test can be composed into a complete scan.

Source: derived here. -/
theorem stackMaskAgreement_run (k : Fin 28 ↪ K) (S : Store K) (t : TreeCode)
    (u v a b : Fin t.1.length) (raw : List Bool) (masks : List ℕ)
    (hraw : bitDecode (α := List ℕ) raw = some masks)
    (h0 : S (k 0) = encodeNat u.val) (h1 : S (k 1) = encodeNat v.val)
    (h2 : S (k 2) = encodeNat a.val) (h3 : S (k 3) = encodeNat b.val)
    (h4 : (S (k 4)).length = u.val) (h5 : (S (k 5)).length = v.val)
    (h6 : (S (k 6)).length = a.val) (h7 : (S (k 7)).length = b.val)
    (h8 : (S (k 8)).length = t.1.length) (h9 : (S (k 9)).length = t.1.length * t.1.length)
    (h10 : S (k 10) = raw ++ List.replicate (t.1.length * t.1.length * t.1.length) false)
    (h11 : S (k 11) = bitEncode (t.2.map undirectedEdgeKey))
    (he : ∀ i : Fin 28, 12 ≤ i.val → S (k i) = []) :
    Works (stackMaskAgreement k)
      (maskAgreementCost t.1.length (S (k 10)).length (S (k 11)).length
        (S (k 0)).length (S (k 1)).length (S (k 2)).length (S (k 3)).length) S
      (some (rawMaskAgreement t masks u v a b, S)) := by
  let ka := maskFirstAdjacencySlots.trans k
  let kb := maskSecondAdjacencySlots.trans k
  let ke := maskEqualitySlots.trans k
  let km := maskAgreementProbeSlots.trans k
  let adjL := decide ((graph t).Adj u v)
  let adjR := decide ((graph t).Adj a b)
  let same := decide (s(u, v) = s(a, b))
  let p := (audMask masks (u, v) a, audMask masks (u, v) b)
  have hsa : ∀ i : Fin 12, 2 ≤ i.val → i ≠ 8 → 12 ≤ (maskFirstAdjacencySlots i).val := by decide
  have hsb : ∀ i : Fin 12, 2 ≤ i.val → i ≠ 8 → 12 ≤ (maskSecondAdjacencySlots i).val := by decide
  have hsm : ∀ i : Fin 14, 7 ≤ i.val → 12 ≤ (maskAgreementProbeSlots i).val := by decide
  have ha := stackPreservedAdjacency_run ka S t u v h0 h1 h11 (fun i hi hn => he _ (hsa i hi hn))
  have hb := stackPreservedAdjacency_run kb S t a b h2 h3 h11 (fun i hi hn => he _ (hsb i hi hn))
  have hEq := stackSameEdge_run ke S u v a b h0 h1 h2 h3 (he 19 (by decide)) (he 20 (by decide))
  have hM := stackMaskPair_run km S u v a b raw masks hraw h4 h5 h6 h7 h8 h9 h10
    (fun i hi => he _ (hsm i hi))
  let cont (l r e : Bool) (z : Bool × Bool) : Program K Bool :=
    pure (if l && r && !e then z.1 == z.2 else true)
  let withMasks (l r e : Bool) := bind (stackMaskPair km) (cont l r e)
  let withSame (l r : Bool) := bind (stackSameEdge ke) (withMasks l r)
  let withRight (l : Bool) := bind (stackPreservedAdjacency kb) (withSame l)
  have hLogic : (if adjL && adjR && !same then p.1 == p.2 else true) =
      rawMaskAgreement t masks u v a b := by
    unfold rawMaskAgreement
    by_cases h : s(u, v) = s(a, b)
    · have hn : ¬ ((graph t).Adj u v ∧ (graph t).Adj a b ∧ s(a, b) ≠ s(u, v)) :=
        fun H => H.2.2 h.symm
      simp only [ite_eq_right hn, show same = true from decide_eq_true h, Bool.not_true,
        Bool.and_false, Bool.false_eq_true, ite_false]
    · have he : same = false := decide_eq_false h
      have hc : s(a, b) ≠ s(u, v) := Ne.symm h
      by_cases hl : (graph t).Adj u v
      · by_cases hr : (graph t).Adj a b
        · have hh := And.intro hl (And.intro hr hc)
          simp only [ite_eq_left hh, show adjL = true from decide_eq_true hl,
            show adjR = true from decide_eq_true hr, he, Bool.true_and, Bool.not_false, ite_true, p]
        · have hn : ¬ ((graph t).Adj u v ∧ (graph t).Adj a b ∧ s(a, b) ≠ s(u, v)) :=
            fun H => hr H.2.1
          simp only [ite_eq_right hn, show adjR = false from decide_eq_false hr, Bool.and_false,
            Bool.false_and, Bool.false_eq_true, ite_false]
      · have hn : ¬ ((graph t).Adj u v ∧ (graph t).Adj a b ∧ s(a, b) ≠ s(u, v)) :=
          fun H => hl H.1
        simp only [ite_eq_right hn, show adjL = false from decide_eq_false hl, Bool.false_and,
          Bool.false_eq_true, ite_false]
  have hEnd : Works (cont adjL adjR same p) 1 S (some (rawMaskAgreement t masks u v a b, S)) := by
    rw [← hLogic]
    exact pure_run (if adjL && adjR && !same then p.1 == p.2 else true) S
  exact bind_some (q := withRight) ha
    (bind_some (q := withSame adjL) hb
      (bind_some (q := withMasks adjL adjR) hEq (bind_some (q := cont adjL adjR same) hM hEnd)))

end WantedExt.Biology.RobinsonFouldsMulTreesWanted
