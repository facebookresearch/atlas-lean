/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortOuterReturn
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Semantics.ClosestSearchBounds

@[expose] public section

/-! # A polynomial/FPT envelope for the concrete outer short-block machine -/

namespace Cslib.Complexity.ClosestShortOuter

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open MetaMathlibExt.TM2Composition (pushBound)
open PermutationConsensus.ClosestSearch (short_search_bound)
open PermutationConsensus.ClosestSearch.ShortLocalTrace

set_option autoImplicit false

def coeffFor (push inner : ℕ) : ℕ := (push + 1) * (5301 + 64 * inner) + 11

/- A fixed coefficient, depending only on the two compiled machines. -/
noncomputable abbrev envelopeCoeff : ℕ :=
  coeffFor (pushBound concrete.machine) ClosestShortRadius.cubicCoeff

private theorem head_code (x : List ℕ) (xs : List (List ℕ)) :
    bitEncode (x :: xs) = delimit (bitEncode x) ++ bitEncode xs := rfl

/- The prepared singleton worklist has exactly one outer frame around the root wire. -/
theorem rootWord_length (x : List ℕ) (xs : List (List ℕ)) (d : ℕ) :
    (rootWord x xs d).length =
      2 * payloadBound (bitEncode x).length (bitEncode (x :: xs)).length d + 1 := by
  simp only [rootWord, DepthFirst.frames_cons, DepthFirst.frames_nil, List.append_nil,
    length_delimit, List.length_append, outerContext_length, List.length_replicate]
  unfold payloadBound contextSize
  omega

/- The two nested visit caps together cost at most the target parameter factor. -/
theorem visitCap_sq_le (d : ℕ) : (visitCap d) ^ 2 ≤ (d + 2) ^ (20 * (d + 1)) := by
  unfold visitCap fanout
  rw [← pow_mul, Nat.mul_comm d 2]
  exact short_search_bound d

private theorem overhead_le {S W L n d : ℕ} (hS : 1 ≤ S) (hW : W ≤ S) (hL : L ≤ S)
    (hn : n ≤ S) (hd : d ≤ S) : overhead W L n d d ≤ 1000 * S ^ 2 := by
  have hdiag : overhead W L n d d ≤ overhead S S S S S := by
    unfold overhead ClosestShortSetup.time ClosestShortChildrenWithContext.bound massCap childCap
      contextSize ClosestShortChildren.bound ClosestShortChildren.positionCost
      ClosestShortChildren.oneCost
    gcongr
  apply hdiag.trans
  have hsq : S ≤ S ^ 2 := le_self_pow hS (by decide)
  unfold overhead ClosestShortSetup.time ClosestShortChildrenWithContext.bound massCap childCap
    contextSize ClosestShortChildren.bound ClosestShortChildren.positionCost
    ClosestShortChildren.oneCost
  ring_nf at *
  omega

private theorem payload_le {W L d S : ℕ} (h : S = L + d + 1) (hw : W ≤ L) :
    payloadBound W L d ≤ 4 * S := by
  unfold payloadBound contextSize
  omega

private theorem frame_le {W L d S : ℕ} (h : S = L + d + 1) (hw : W ≤ L) :
    frameBound W L d ≤ 2106 * S ^ 3 := by
  have hd : d ≤ S := by omega
  have hfan : fanout d ≤ 234 * S ^ 2 := by
    unfold fanout
    calc
      _ ≤ (18 * S) * (13 * S) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hp := payload_le h hw
  unfold frameBound
  calc
    _ ≤ (234 * S ^ 2) * (9 * S) := Nat.mul_le_mul hfan (by omega)
    _ = _ := by ring

private theorem visit_le {W L n d m S : ℕ} (h : S = L + d + 1) (hw : W ≤ L)
    (hn : n ≤ L) (hm : m ≤ L) :
    DepthFirst.visitTime (payloadBound W L d) (frameBound W L d)
      (localBound W L n d m (innerBound W d)) ≤
        (5300 + 64 * ClosestShortRadius.cubicCoeff) * S ^ 4 * visitCap d := by
  let V := visitCap d
  let C := ClosestShortRadius.cubicCoeff
  have hS : 1 ≤ S := by omega
  have hV : 1 ≤ V := visitCap_pos d
  have hPow (j : ℕ) (hj : j ≤ 4) : S ^ j ≤ S ^ 4 :=
    Nat.pow_le_pow_right (by omega) hj
  have h₁ : S ≤ S ^ 4 := by simpa only [pow_one] using hPow 1 (by decide)
  have h₂ := hPow 2 (by decide)
  have h₃ := hPow 3 (by decide)
  have h₀ : 1 ≤ S ^ 4 := hS.trans h₁
  have hp := payload_le h hw
  have hf := frame_le h hw
  have ho := overhead_le hS (by omega : W ≤ S) (by omega : L ≤ S)
    (by omega : n ≤ S) (by omega : d ≤ S)
  have hInner : innerBound W d * m ≤ 64 * C * S ^ 4 * V := by
    have hb : 2 * W + d + 1 ≤ 4 * S := by omega
    unfold innerBound
    calc
      _ ≤ (C * (4 * S) ^ 3 * V) * S :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hb 3))) (by omega)
      _ = _ := by ring
  have hTape : 2 * payloadBound W L d + 2 * frameBound W L d + overhead W L n d d + 6 ≤
      5300 * S ^ 4 := by omega
  have hTape' : 5300 * S ^ 4 ≤ (5300 * S ^ 4) * V :=
    by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (5300 * S ^ 4) hV
  unfold DepthFirst.visitTime localBound
  calc
    _ = (2 * payloadBound W L d + 2 * frameBound W L d + overhead W L n d d + 6) +
      innerBound W d * m := by ring
    _ ≤ (5300 * S ^ 4) * V + 64 * C * S ^ 4 * V := Nat.add_le_add (hTape.trans hTape') hInner
    _ = _ := by ring

private theorem clock_arithmetic {S V C P I T : ℕ}
    (hS : 1 ≤ S) (hV : 1 ≤ V) (hRoot : I ≤ 9 * S)
    (hTime : T ≤ (5300 + 64 * C) * S ^ 4 * V) :
    let steps := V * T + 1
    steps + (I + P * steps) + 2 ≤ ((P + 1) * (5301 + 64 * C) + 11) * S ^ 4 * V ^ 2 := by
  let steps := V * T + 1
  have hV₂ : 1 ≤ V ^ 2 := Nat.pow_pos (by omega)
  have hS₄ : 1 ≤ S ^ 4 := Nat.pow_pos (by omega)
  have hOne : 1 ≤ S ^ 4 * V ^ 2 := Nat.mul_le_mul hS₄ hV₂
  have hStep : steps ≤ (5301 + 64 * C) * S ^ 4 * V ^ 2 := by
    calc
      _ ≤ V * ((5300 + 64 * C) * S ^ 4 * V) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hTime) _
      _ ≤ V * ((5300 + 64 * C) * S ^ 4 * V) + S ^ 4 * V ^ 2 := Nat.add_le_add_left hOne _
      _ = _ := by ring
  have hSle : S ≤ S ^ 4 := le_self_pow hS (by decide)
  have hRoot' : I + 2 ≤ 11 * S ^ 4 * V ^ 2 := by
    calc
      _ ≤ 11 * S ^ 4 := by omega
      _ ≤ _ := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (11 * S ^ 4) hV₂
  change steps + (I + P * steps) + 2 ≤ _
  calc
    _ = (P + 1) * steps + (I + 2) := by ring
    _ ≤ (P + 1) * ((5301 + 64 * C) * S ^ 4 * V ^ 2) + 11 * S ^ 4 * V ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hStep) hRoot'
    _ = _ := by ring

private theorem haltTime_arithmetic {K A : Type} [DecidableEq K] [DecidableEq A]
    [Fintype K] [Fintype A] (machine : DepthFirst.Component K A)
    {S V C I B F T G : ℕ} (hS : 1 ≤ S) (hV : 1 ≤ V) (hRoot : I ≤ 9 * S)
    (hTime : DepthFirst.visitTime B F T ≤ (5300 + 64 * C) * S ^ 4 * V)
    (hG : V ^ 2 ≤ G) : machine.haltTime I B F T V ≤ coeffFor (pushBound machine.machine) C *
      S ^ 4 * G := by
  unfold coeffFor DepthFirst.Component.haltTime
  have h := clock_arithmetic (P := pushBound machine.machine) hS hV hRoot hTime
  exact Nat.le_trans h (Nat.mul_le_mul_left _ hG)

/- The exact clock in `concrete_root_return` is bounded by a fourth-degree polynomial in
`L + d + 1` times the target FPT factor, for `L` the canonical row-family bit length. -/
theorem concrete_root_time_le (x : List ℕ) (xs : List (List ℕ)) (d : ℕ) :
    let W := (bitEncode x).length
    let L := (bitEncode (x :: xs)).length
    concrete.haltTime (rootWord x xs d).length (payloadBound W L d) (frameBound W L d)
        (localBound W L x.length d (x :: xs).length (innerBound W d)) (visitCap d) ≤
      envelopeCoeff * (L + d + 1) ^ 4 * (d + 2) ^ (20 * (d + 1)) := by
  let W := (bitEncode x).length
  let L := (bitEncode (x :: xs)).length
  let S := L + d + 1
  let V := visitCap d
  let B := payloadBound W L d
  let F := frameBound W L d
  let T := localBound W L x.length d (x :: xs).length (innerBound W d)
  have hW : W ≤ L := by
    change (bitEncode x).length ≤ (bitEncode (x :: xs)).length
    rw [head_code, List.length_append, length_delimit]
    omega
  have hn : x.length ≤ L := (PolynomialEncoding.decoded_list_length_le
    (bitDecode_bitEncode x)).trans hW
  have hm : (x :: xs).length ≤ L :=
    PolynomialEncoding.decoded_list_length_le (bitDecode_bitEncode (x :: xs))
  have hS : 1 ≤ S := by dsimp only [S]; omega
  have hRoot : (rootWord x xs d).length ≤ 9 * S := by
    rw [rootWord_length]
    have hp : B ≤ 4 * S := payload_le rfl hW
    change 2 * B + 1 ≤ _
    omega
  have hv : DepthFirst.visitTime B F T ≤
      (5300 + 64 * ClosestShortRadius.cubicCoeff) * S ^ 4 * V := visit_le rfl hW hn hm
  have hh := haltTime_arithmetic concrete (S := S) (V := V) (C := ClosestShortRadius.cubicCoeff)
    (I := (rootWord x xs d).length) (B := B) (F := F) (T := T)
    (G := (d + 2) ^ (20 * (d + 1))) hS (visitCap_pos d) hRoot hv (visitCap_sq_le d)
  exact hh

end Cslib.Complexity.ClosestShortOuter
