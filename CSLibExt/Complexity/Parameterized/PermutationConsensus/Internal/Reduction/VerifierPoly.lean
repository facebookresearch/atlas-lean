/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.PairEncodingConverter
public import CSLibExt.Computability.Complexity.BoolClosure
public import CSLibExt.Computability.Complexity.MapFirst
public import CSLibExt.Computability.Complexity.Preimage

/-! # Polynomial-time algebra for the advice verifier

Typed functions on nested pairs of bit strings are reduced to raw bit-string maps by the
canonical encoding `bitEncode` and the finite-state scans of `StreamScan`.
-/

@[expose] public section

namespace Cslib.Complexity.PermutationConsensus.VerifierPoly

open MetaMathlibExt MetaMathlibExt.ComplexityTheory BitstringEncoding
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.StreamScan

/-- Pairing two polynomial-time bit-string maps. -/
theorem polyPair' {f g : List Bool → List Bool} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun x => (f x, g x)) :=
  ((isPolyTime_dup.comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

/-- Reading off the canonical encoding of any value as a bit string takes polynomial time. -/
theorem isPolyTime_bitEncode {α : Type} [BitstringEncoding α] :
    IsPolyTime (fun a : α => bitEncode a) := by
  let step (_ : Unit) (b : Bool) : Unit × List Bool := ((), [true, b, false])
  have h : IsPolyTime (scan step (fun _ => []) ()) := polyScan step (fun _ => []) ()
  apply polyEncoded h
  intro a
  have key : ∀ l : List Bool, scan step (fun _ => []) () l = DenseSAT.Converter.encSnd l := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp only [scan, step, DenseSAT.Converter.encSnd,
        List.flatMap_cons] at ih ⊢; rw [ih]
  rw [DenseSAT.Converter.bitEncode_list (bitEncode a)]
  exact key _

lemma field_bitEncode_pair (a b : List Bool) :
    field true false (bitEncode ((a, b) : List Bool × List Bool)) = bitEncode a ∧
    field false true (bitEncode ((a, b) : List Bool × List Bool)) = bitEncode b := by
  constructor <;>
  · change field _ _ (delimit (bitEncode a) ++ bitEncode b) = _
    simp [field_delimit]

/-- Pairing two polynomial-time maps out of the bit strings, with arbitrary encodable outputs. -/
theorem polyPairGen {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    {f : List Bool → β} {g : List Bool → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime (fun s => (f s, g s)) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h1 : IsPolyTime (fun t => bitEncode (f (unframeBits t))) :=
    (hu.comp hf).comp isPolyTime_bitEncode
  have h2 : IsPolyTime (fun t => bitEncode (g (unframeBits t))) :=
    (hu.comp hg).comp isPolyTime_bitEncode
  have hF : IsPolyTime (fun t => delimit (bitEncode (f (unframeBits t))) ++
      bitEncode (g (unframeBits t))) := polyAppend (h1.comp polyDelimit) h2
  apply polyEncoded hF
  intro s
  simp only [unframeBits_encode]
  rfl

/-- The advice verifier: the first test looks for `f x` among the words coded by the witness, the
second looks for the compression of the witness among the words coded by the advice. -/
theorem isPolyTime_verifier {f : List Bool → List Bool} (hf : IsPolyTime f)
    {dec : List Bool → List (List Bool)} (hdec : IsPolyTime dec)
    {mem : List Bool × List (List Bool) → Bool} (hmem : IsPolyTime mem)
    {cw : List (List Bool) → List Bool} (hcw : IsPolyTime cw) :
    IsPolyTime (fun p : (List Bool × List Bool) × List Bool =>
      mem (f p.1.1, dec p.2) && mem (cw (dec p.2), dec p.1.2)) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hFx : IsPolyTime (fun s => unframeBits (field true false (field true false s))) :=
    ((polyField true false).comp (polyField true false)).comp hu
  have hFadv : IsPolyTime (fun s => unframeBits (field false true (field true false s))) :=
    ((polyField true false).comp (polyField false true)).comp hu
  have hFw : IsPolyTime (fun s => unframeBits (field false true s)) :=
    (polyField false true).comp hu
  have hG1 : IsPolyTime (fun s => mem (f (unframeBits (field true false (field true false s))),
      dec (unframeBits (field false true s)))) :=
    (polyPairGen (hFx.comp hf) (hFw.comp hdec)).comp hmem
  have hG2 : IsPolyTime (fun s => mem (cw (dec (unframeBits (field false true s))),
      dec (unframeBits (field false true (field true false s))))) :=
    (polyPairGen ((hFw.comp hdec).comp hcw) (hFadv.comp hdec)).comp hmem
  have hQ := IsPolyTime.combine Bool.and hG1 hG2
  have hR := (isPolyTime_bitEncode (α := (List Bool × List Bool) × List Bool)).comp hQ
  convert hR using 1
  funext p
  obtain ⟨⟨x, adv⟩, w⟩ := p
  have h1 : bitEncode (((x, adv), w) : (List Bool × List Bool) × List Bool) =
      delimit (bitEncode ((x, adv) : List Bool × List Bool)) ++ bitEncode w := rfl
  have e1 : field true false (bitEncode (((x, adv), w) : (List Bool × List Bool) × List Bool)) =
      bitEncode ((x, adv) : List Bool × List Bool) := by
    rw [h1]; simp [field_delimit]
  have e2 : field false true (bitEncode (((x, adv), w) : (List Bool × List Bool) × List Bool)) =
      bitEncode w := by
    rw [h1]; simp [field_delimit]
  simp only [Function.comp_apply, e1, e2, (field_bitEncode_pair x adv).1,
    (field_bitEncode_pair x adv).2, unframeBits_encode]

end Cslib.Complexity.PermutationConsensus.VerifierPoly
