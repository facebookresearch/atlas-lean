/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostWireLabelSpec
public import CSLibExt.Complexity.NPComplete.EulerianTurningCostEdgeClearMachine

/-!
# Emitting one canonical wire edge

Both endpoints use the same numerical label routine. A boundary is represented by the pair
`(q, q)`, where `q` exceeds every valid wire index: the routine leaves all wires unchanged at
that boundary. Computed labels are discarded after the row is written.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine

open Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open Cslib.Complexity.PolynomialEncoding
open StackProgram.Code.Partial StackWords

variable {K : Type} [DecidableEq K]

/-- The boundary's artificial switch positions do not affect the wire rank. -/
theorem layerWireLabel_boundary {q w : ℕ} (base : ℕ) (h : w < q) :
    layerWireLabel base q q w = base + w := by
  simp [layerWireLabel, representativeWire, retainedWireRank, h, h.ne]

/-- A single loaded layer address consists of a base and two switch positions. -/
abbrev LayerAddress := ℕ × ℕ × ℕ

/-- The exact label of a wire given the loaded base and switch positions. -/
def LayerAddress.label (x : LayerAddress) (w : ℕ) : ℕ := layerWireLabel x.1 x.2.1 x.2.2 w

/-- The numeric operands in a loaded address and a single wire are bounded by generated counts. -/
def LayerAddress.Bounded (x : LayerAddress) (N : ℕ) : Prop :=
  x.1 ≤ N ∧ x.2.1 ≤ N ∧ x.2.2 ≤ N

/-- A numerical label costs at most the base plus the larger of two wire indices. -/
theorem LayerAddress.label_le (x : LayerAddress) {w N : ℕ} (hx : x.Bounded N) (hw : w ≤ N) :
    x.label w ≤ 2 * N := by
  have hrep : representativeWire x.2.1 x.2.2 w ≤ N := by
    unfold representativeWire
    split
    · exact hx.2.1
    · exact hw
  have hr : retainedWireRank x.2.2 (representativeWire x.2.1 x.2.2 w) ≤ N := by
    unfold retainedWireRank
    split
    · exact hrep
    · exact (Nat.sub_le _ _).trans hrep
  have hb := hx.1
  unfold LayerAddress.label layerWireLabel
  omega

/-- The two endpoint addresses occupy slots 0–2 and 3–5; slot 6 holds the common wire. -/
def gapEndpointIndices (right : Bool) : Fin 10 ↪ Fin 16 where
  toFun i := match i.val with
    | 0 => if right then 3 else 0
    | 1 => if right then 4 else 1
    | 2 => if right then 5 else 2
    | 3 => 6
    | 4 => 7
    | 5 => 8
    | 6 => if right then 10 else 9
    | 7 => 11
    | 8 => 12
    | _ => 13
  inj' := by cases right <;> decide

/-- Keep both labels, share the same four edge-writer scratch words, and write to slot 15. -/
def gapEdgePrintIndices : Fin 7 ↪ Fin 16 where
  toFun i := ⟨i.val + 9, by have := i.isLt; omega⟩
  inj' := by decide

/-- Load one layer address from three embedded store positions. -/
def LayerAddress.Loaded (x : LayerAddress) (l : Fin 10 ↪ K) (S : Store K) : Prop :=
  S (l 0) = cnt true x.1 ∧ S (l 1) = cnt true x.2.1 ∧ S (l 2) = cnt true x.2.2

/-- The edge program leaves the loaded left/right addresses and common wire unchanged. -/
noncomputable def emitGapWire (l : Fin 16 ↪ K) : Program K Unit :=
  bind (layerWireProgram ((gapEndpointIndices false).trans l)) fun _ =>
    bind (layerWireProgram ((gapEndpointIndices true).trans l)) fun _ =>
      emitEdgeAndClear (gapEdgePrintIndices.trans l)

/-- Both endpoint runs and the canonical row write are bounded by generated counts. -/
def gapWireBound (N : ℕ) : ℕ :=
  let M := 2 * N
  2 * (M * (2 * M + 3) + 6 * M + 5) + 2 * M + 40 * N + 50

/-- From the two addresses and a wire, the program emits exactly one ordered canonical frame. -/
theorem emitGapWire_run (l : Fin 16 ↪ K) (S : Store K) (left right : LayerAddress) (w N : ℕ)
    (hL : left.Bounded N) (hR : right.Bounded N) (hw : w ≤ N)
    (hl : left.Loaded ((gapEndpointIndices false).trans l) S)
    (hr : right.Loaded ((gapEndpointIndices true).trans l) S) (hs : S (l 6) = cnt true w)
    (he : ∀ i : Fin 16, 7 ≤ i.val → i.val < 15 → S (l i) = []) :
    Works (emitGapWire l) (gapWireBound N) S
      (some ((), update S (l 15)
        ((delimit (bitEncode (left.label w, right.label w))).reverse ++ S (l 15)))) := by
  let p := (gapEndpointIndices false).trans l
  let q := (gapEndpointIndices true).trans l
  let r := gapEdgePrintIndices.trans l
  let a := left.label w
  let b := right.label w
  let T := update S (l 9) (cnt true a)
  let U := setTwo S (l 9) (l 10) (cnt true a) (cnt true b)
  let out := (delimit (bitEncode (a, b))).reverse ++ S (l 15)
  have ne {i j : Fin 16} (h : i ≠ j) : l i ≠ l j := fun e => h (l.injective e)
  have hLeft (i : Fin 10) (hi : 4 ≤ i.val) : S (p i) = [] := by
    have h : ∀ i : Fin 10, 4 ≤ i.val →
        7 ≤ (gapEndpointIndices false i).val ∧ (gapEndpointIndices false i).val < 15 := by decide
    exact he _ (h i hi).1 (h i hi).2
  have hi := layerWireProgram_run p S _ _ _ w N hL.1 hL.2.1 hL.2.2 hw
    hl.1 hl.2.1 hl.2.2 hs hLeft
  have ht (j : Fin 16) (hj : j ≠ 9) : T (l j) = S (l j) := update_of_ne (ne hj) _ _
  have hRight (i : Fin 10) (hi : 4 ≤ i.val) : T (q i) = [] := by
    have hh : ∀ i : Fin 10, 4 ≤ i.val →
        (7 ≤ (gapEndpointIndices true i).val ∧ (gapEndpointIndices true i).val < 15) ∧
          gapEndpointIndices true i ≠ 9 := by decide
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hh i hi
    exact (ht _ h₃).trans (he _ h₁ h₂)
  have hj := layerWireProgram_run q T _ _ _ w N hR.1 hR.2.1 hR.2.2 hw
    ((ht 3 (by decide)).trans hr.1) ((ht 4 (by decide)).trans hr.2.1)
    ((ht 5 (by decide)).trans hr.2.2) ((ht 6 (by decide)).trans hs) hRight
  have hu₀ : U (r 0) = cnt true a := by change U (l 9) = _; simp [U, setTwo]
  have hu₁ : U (r 1) = cnt true b := update_self _ _ _
  have huW (i : Fin 4) : U (edgeRowWork r i) = [] := by
    let j : Fin 16 := ⟨11 + i.val, by have := i.isLt; omega⟩
    have hj : edgeRowWork r i = l j := by
      have h : ∀ i : Fin 4, (edgeRowWork gapEdgePrintIndices i).val = 11 + i.val := by decide
      have hi : edgeRowWork gapEdgePrintIndices i = j := Fin.ext (h i)
      exact congrArg l hi
    have hz (k : Fin 16) (hk : k.val < 11) : j ≠ k := by
      intro e
      have h := congrArg Fin.val e
      change 11 + i.val = k.val at h
      omega
    rw [hj]
    simp only [U, setTwo, update_of_ne (ne (hz 9 (by decide))),
      update_of_ne (ne (hz 10 (by decide)))]
    exact he j (by dsimp [j]; omega) (by have := i.isLt; dsimp [j]; omega)
  have ha := left.label_le hL hw
  have hb := right.label_le hR hw
  have hPrint := emitEdgeAndClear_run r U a b (2 * N) ha hb hu₀ hu₁ huW
  have hu₁₅ : U (r 6) = S (l 15) := by change U (l 15) = _; simp [U, setTwo]
  rw [hu₁₅] at hPrint
  have hStore : update (setTwo U (r 0) (r 1) [] []) (r 6) out = update S (l 15) out := by
    change update (setTwo U (l 9) (l 10) [] []) (l 15) out = _
    funext k
    by_cases h9 : k = l 9
    · subst k; simp [setTwo, he 9 (by decide) (by decide)]
    by_cases h10 : k = l 10
    · subst k; simp [setTwo, he 10 (by decide) (by decide)]
    by_cases h15 : k = l 15
    · subst k; simp
    simp only [U, setTwo, update_of_ne h9, update_of_ne h10, update_of_ne h15]
  change Works (emitEdgeAndClear r) _ U
    (some ((), update (setTwo U (r 0) (r 1) [] []) (r 6) out)) at hPrint
  rw [hStore] at hPrint
  have h := bind_some (q := fun _ => bind (layerWireProgram q) (fun _ => emitEdgeAndClear r))
    hi (bind_some (q := fun _ => emitEdgeAndClear r) hj hPrint)
  refine h.mono ?_
  change a ≤ 2 * N at ha
  change b ≤ 2 * N at hb
  dsimp only [gapWireBound]
  omega

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.Machine
