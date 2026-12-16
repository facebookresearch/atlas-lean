/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.StringToGraphMatching
public import CSLibExt.Computability.Complexity.BoolClosure
public import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
public import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
public import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
public import CSLibExt.Computability.Complexity.PolynomialEncoding.ZipXor
public import CSLibExt.Computability.Complexity.PairProjection
public import CSLibExt.Computability.Complexity.MapFirst
public import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
public import CSLibExt.Computability.Complexity.SSVerifierSum
public import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Binary string-to-graph compatibility is in NP

This module proves the membership half of Dondi, Mauri and Zoppis's Theorem 2. The proof of that
theorem observes that a proposed path can be tested for compatibility in polynomial time (§3.2,
Theorem 2, proof, p. 7).

## Proof sketch

Empty vertex labels mean that a compatible path need not itself be bounded by the query length.
We derive a polynomial bound here by erasing loops from the path's states
`(vertex, remaining query suffix)`. This preserves the path and its spelling while leaving at most
`N * (|s| + 1)` states.

The certificate records the original and edited labels, edge-bound constraints, path-vertex
constraints, two endpoint constraints, and the first and last vertices. A finite-stack verifier
checks framing, graph bounds, label lengths, edge projections, path spelling and continuity using
polynomial-time CSP and subset-sum verifier components. Soundness reconstructs a compatible path
from every accepting certificate, including noncanonical encodings of natural numbers; completeness
preserves those raw endpoint encodings and proves the certificate polynomially bounded.

## References

* [R. Dondi, G. Mauri and I. Zoppis, *Complexity issues of string to graph approximate
  matching* (§3.2, Theorem 2, p. 7)][dondi2020complexity].
-/

@[expose] public section

namespace List

variable {α : Type*} [BEq α] [LawfulBEq α]

private noncomputable def loopErase : (l : List α) → List α
  | [] => []
  | a :: l => if _h : a ∈ l then loopErase (l.drop (l.idxOf a)) else a :: loopErase l
termination_by l => l.length

private theorem loopErase_sublist : ∀ l : List α, loopErase l <+ l := by
  intro l
  fun_induction loopErase l
  case case1 => exact List.Sublist.refl []
  case case2 a l h ih =>
    exact (ih.trans (List.drop_suffix _ _).sublist).trans (List.tail_sublist (a :: l))
  case case3 a l h ih =>
    exact ih.cons_cons a

private theorem loopErase_nodup : ∀ l : List α, (loopErase l).Nodup := by
  intro l
  fun_induction loopErase l
  case case1 => exact List.nodup_nil
  case case2 a l h ih => exact ih
  case case3 a l h ih =>
    rw [List.nodup_cons]
    exact ⟨fun ha => h ((loopErase_sublist l).subset ha), ih⟩

private theorem loopErase_head? : ∀ l : List α, (loopErase l).head? = l.head? := by
  intro l
  fun_induction loopErase l
  case case1 => rfl
  case case2 a l h ih =>
    have hidx : l.idxOf a < l.length := List.idxOf_lt_length_of_mem h
    rw [ih, List.head?_drop, List.getElem?_eq_getElem hidx, List.getElem_idxOf hidx]
    rfl
  case case3 => rfl

private theorem loopErase_getLast? : ∀ l : List α, (loopErase l).getLast? = l.getLast? := by
  intro l
  fun_induction loopErase l
  case case1 => rfl
  case case2 a l h ih =>
    have hidx : l.idxOf a < l.length := List.idxOf_lt_length_of_mem h
    rw [ih, List.getLast?_drop, ite_eq_right (by omega)]
    cases l with
    | nil => simp at h
    | cons b l => simp [List.getLast?_cons]
  case case3 a l h ih =>
    simp only [List.getLast?_cons]
    rw [ih]

variable {R : α → α → Prop}

private theorem loopErase_isChain : ∀ {l : List α}, l.IsChain R → (loopErase l).IsChain R := by
  intro l hl
  fun_induction loopErase l
  case case1 => exact List.isChain_nil
  case case2 a l h ih => exact ih (hl.tail.drop (l.idxOf a))
  case case3 a l h ih =>
    apply (ih hl.tail).cons
    intro y hy
    apply hl.rel_head?
    rwa [← loopErase_head? l]

end List

namespace Domains.Biology.ComputationalBiology.StringToGraphMatching

namespace BoundedCompatiblePath

variable {V α : Type*}

private abbrev words (τ : V → List α) (p : List V) : List α :=
  (p.map τ).flatten

private def suffixStates (τ : V → List α) : List V → List (V × List α)
  | [] => []
  | v :: p => (v, words τ (v :: p)) :: suffixStates τ p

private def SuffixStep (R : V → V → Prop) (τ : V → List α) :
    V × List α → V × List α → Prop :=
  fun a b => R a.1 b.1 ∧ a.2 = τ a.1 ++ b.2

private theorem suffixStates_map_fst (τ : V → List α) :
    ∀ p, (suffixStates τ p).map Prod.fst = p
  | [] => rfl
  | _ :: p => by simp [suffixStates, suffixStates_map_fst τ p]

private theorem suffixStates_isChain (R : V → V → Prop) (τ : V → List α) :
    ∀ {p}, p.IsChain R → (suffixStates τ p).IsChain (SuffixStep R τ)
  | [], _ => List.isChain_nil
  | [a], _ => by simp [suffixStates]
  | a :: b :: p, h => by
      change List.IsChain (SuffixStep R τ)
        ((a, words τ (a :: b :: p)) ::
          (b, words τ (b :: p)) :: suffixStates τ p)
      rw [List.isChain_cons_cons]
      exact ⟨⟨h.rel, rfl⟩, suffixStates_isChain R τ h.tail⟩

private theorem suffixStates_getLast? (τ : V → List α) :
    ∀ p, (suffixStates τ p).getLast? = p.getLast?.map fun v => (v, τ v)
  | [] => rfl
  | v :: p => by
      cases p with
      | nil => simp [suffixStates, words]
      | cons w p =>
          simpa [suffixStates, List.getLast?_cons] using suffixStates_getLast? τ (w :: p)

private theorem mem_suffixStates_suffix (τ : V → List α) {p : List V} {z : V × List α}
    (hz : z ∈ suffixStates τ p) : z.2 <:+ words τ p := by
  induction p with
  | nil => simp [suffixStates] at hz
  | cons v p ih =>
      rw [suffixStates, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨[], rfl⟩
      · exact (ih hz).trans ⟨τ v, by simp [words]⟩

private theorem words_eq_head_suffix {R : V → V → Prop} {τ : V → List α} :
    ∀ {q : List (V × List α)},
      q.IsChain (SuffixStep R τ) →
      (∀ z ∈ q.getLast?, z.2 = τ z.1) →
      words τ (q.map Prod.fst) = (q.head?.map Prod.snd).getD []
  | [], _, _ => by simp [words]
  | [z], _, hlast => by
      have hz := hlast z (by simp)
      simpa [words] using hz.symm
  | a :: b :: q, hchain, hlast => by
      have htail := words_eq_head_suffix hchain.tail hlast
      change words τ (b.1 :: q.map Prod.fst) = b.2 at htail
      change τ a.1 ++ words τ (b.1 :: q.map Prod.fst) = a.2
      rw [htail]
      exact hchain.rel.2.symm

private theorem bounded_path {n : ℕ} [BEq α] [LawfulBEq α]
    (R : Fin n → Fin n → Prop) (τ : Fin n → List α) (s : List α)
    {p : List (Fin n)} (hp : p.IsChain R) (hspell : words τ p = s) :
    ∃ q : List (Fin n), q.IsChain R ∧ words τ q = s ∧
      q.length ≤ n * (s.length + 1) := by
  classical
  let states := suffixStates τ p
  let erased := List.loopErase states
  let q := erased.map Prod.fst
  have hstates : states.IsChain (SuffixStep R τ) := suffixStates_isChain R τ hp
  have herased : erased.IsChain (SuffixStep R τ) := List.loopErase_isChain hstates
  have hq : q.IsChain R := by
    change (erased.map Prod.fst).IsChain R
    rw [List.isChain_map]
    apply herased.imp
    intro a b hab
    exact hab.1
  have hlast : ∀ z ∈ erased.getLast?, z.2 = τ z.1 := by
    intro z hz
    simp only [erased, List.loopErase_getLast?, states, suffixStates_getLast?] at hz
    cases hlastp : p.getLast? with
    | none => simp [hlastp] at hz
    | some v =>
        simp [hlastp] at hz
        subst z
        rfl
  have hhead : (erased.head?.map Prod.snd).getD [] = words τ p := by
    simp only [erased, List.loopErase_head?, states]
    cases p <;> simp [suffixStates, words]
  have hqspell : words τ q = s := by
    rw [words_eq_head_suffix herased hlast, hhead, hspell]
  have hsuffix : ∀ z ∈ erased, z.2 <:+ s := by
    intro z hz
    simp only [erased] at hz
    have hz' := (List.loopErase_sublist states).subset hz
    rw [← hspell]
    exact mem_suffixStates_suffix τ hz'
  let code : {z // z ∈ erased} → Fin n × Fin (s.length + 1) := fun z =>
    (z.1.1, ⟨z.1.2.length, Nat.lt_succ_of_le (hsuffix z.1 z.2).length_le⟩)
  have hcode : Function.Injective code := by
    intro a b hab
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun z : Fin n × Fin (s.length + 1) => z.1) hab
    · have hlen : a.1.2.length = b.1.2.length :=
        congrArg (fun z : Fin n × Fin (s.length + 1) => z.2.val) hab
      have ha := (List.suffix_iff_eq_drop).1 (hsuffix a.1 a.2)
      have hb := (List.suffix_iff_eq_drop).1 (hsuffix b.1 b.2)
      rw [ha, hb, hlen]
  let coded := erased.attach.map code
  have hcoded : coded.Nodup := (List.nodup_attach.mpr (List.loopErase_nodup states)).map hcode
  have hbound : erased.length ≤ n * (s.length + 1) := by
    calc
      erased.length = coded.length := by simp [coded]
      _ = coded.toFinset.card := (List.toFinset_card_of_nodup hcoded).symm
      _ ≤ (Finset.univ : Finset (Fin n × Fin (s.length + 1))).card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n * (s.length + 1) := by simp
  exact ⟨q, hq, hqspell, by simpa [q] using hbound⟩

private theorem bounded_path_bool {n : ℕ} (R : Fin n → Fin n → Prop)
    (τ : Fin n → List Bool) (s : List Bool) {p : List (Fin n)}
    (hp : p.IsChain R) (hspell : (p.map τ).flatten = s) :
    ∃ q : List (Fin n), q.IsChain R ∧ (q.map τ).flatten = s ∧
      q.length ≤ n * (s.length + 1) := by
  simpa [words] using bounded_path R τ s hp hspell

end BoundedCompatiblePath


open Turing Function MetaMathlibExt BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Bits := List Bool

private theorem polyPair {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun x => (f x, g x) :=
  (((isPolyTime_dup).comp hg.map_fst).comp isPolyTime_swap).comp hf.map_fst

private def allFalseStep (ok b : Bool) : Bool × Bits := (ok && !b, [])

private theorem allFalseScan (x : Bits) (ok : Bool) :
    scan allFalseStep (fun b => [b]) ok x = [ok && x.all (!·)] := by
  induction x generalizing ok with
  | nil => simp [scan]
  | cons b x ih => simp [scan, allFalseStep, ih, Bool.and_assoc]

private theorem polyAllFalse : IsPolyTime fun x : Bits => x.all (!·) := by
  have hhead : IsPolyTime fun x : Bits => x.headD false :=
    (isPolyTime_dup).comp (isPolyTime_heads fun b _ => b)
  have h := (polyScan allFalseStep (fun b => [b]) true).comp hhead
  simpa [Function.comp_def, allFalseScan] using h

private def rawEq (q : Bits × Bits) : Bool :=
  decide (q.1.length ≤ q.2.length) &&
    decide (q.2.length ≤ q.1.length) &&
      (List.zipWith xor q.1 q.2).all (!·)

private theorem polyRawEq : IsPolyTime rawEq := by
  have hle : IsPolyTime fun q : Bits × Bits => decide (q.1.length ≤ q.2.length) :=
    (isPolyTime_swap).comp polyLengthLe
  have hge : IsPolyTime fun q : Bits × Bits => decide (q.2.length ≤ q.1.length) :=
    polyLengthLe
  have hbits : IsPolyTime fun q : Bits × Bits =>
      (List.zipWith xor q.1 q.2).all (!·) :=
    PolynomialEncoding.ZipXor.isPolyTime_zipWith_xor.comp polyAllFalse
  exact polyCombinePair (polyCombinePair hle hge) hbits

private theorem zipXor_all_false_iff (x y : Bits) (h : x.length = y.length) :
    (List.zipWith xor x y).all (!·) = true ↔ x = y := by
  induction x generalizing y with
  | nil =>
      cases y <;> simp_all
  | cons a x ih =>
      cases y with
      | nil => simp at h
      | cons b y =>
          have ht : x.length = y.length := by simpa using h
          cases a <;> cases b <;> simp [ih y ht]

private theorem rawEq_iff (x y : Bits) : rawEq (x, y) = true ↔ x = y := by
  simp only [rawEq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hxy, hyx⟩, hz⟩
    have hlen : x.length = y.length := Nat.le_antisymm hxy hyx
    exact (zipXor_all_false_iff x y hlen).mp hz
  · intro hxy
    subst y
    simp

private def countGuardInput (s : Bits) : Bits :=
  delimit (FramedCNF.normalizeNat (unframeBits (field true false s))) ++
    marks (delimit (Computability.encodeNat 1))
      (unframeBits (field false true s))

private def countGuardMask (s : Bits) : Bits :=
  marks [true] (unframeBits (field false true s))

private def countGuard (q : Bits × Bits) : Bool :=
  SSVerify.ssCheck (countGuardInput (bitEncode q)) (countGuardMask (bitEncode q))

private theorem polyCountGuard : IsPolyTime countGuard := by
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have htarg := ((((polyField true false).comp hu).comp
    FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp polyDelimit)
  have hframes : IsPolyTime fun s : Bits => unframeBits (field false true s) :=
    (polyField false true).comp hu
  have hitems : IsPolyTime fun s : Bits =>
      marks (delimit (Computability.encodeNat 1))
        (unframeBits (field false true s)) :=
    hframes.comp (polyBlocks [] (fun _ => [])
      (fun _ => delimit (Computability.encodeNat 1)))
  have hmask : IsPolyTime countGuardMask :=
    hframes.comp (polyBlocks [] (fun _ => []) (fun _ => [true]))
  have hinput : IsPolyTime countGuardInput := polyAppend htarg hitems
  have ht := (polyPair hinput hmask).comp isPolyTime_ssCheck
  obtain ⟨m⟩ := ht
  obtain ⟨mach⟩ := tm2ComputableInPolyTime_comp (f := id)
    (g := fun s => SSVerify.ssCheck (countGuardInput s) (countGuardMask s))
    DenseSAT.EncodeBits.computable m
  refine ⟨{ mach with outputsFun := fun q => ?_ }⟩
  exact mach.outputsFun (bitEncode q)

private theorem singleton_flatten (n : ℕ) :
    (List.replicate n [true]).flatten = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem ones_frames (n : ℕ) :
    (List.replicate n (delimit (Computability.encodeNat 1))).flatten =
      (List.replicate n 1).flatMap fun a => delimit (Computability.encodeNat a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem countGuard_spec (target : Bits) (ps : List Bits) :
    countGuard (target, (ps.map delimit).flatten) = true ↔
      ps.length = Computability.decodeNat target := by
  simp only [countGuard, countGuardInput, countGuardMask]
  change SSVerify.ssCheck
    (delimit (FramedCNF.normalizeNat
      (unframeBits (field true false
        (delimit (bitEncode target) ++ bitEncode (ps.map delimit).flatten)))) ++
      marks (delimit (Computability.encodeNat 1))
        (unframeBits (field false true
          (delimit (bitEncode target) ++ bitEncode (ps.map delimit).flatten))))
    (marks [true]
      (unframeBits (field false true
        (delimit (bitEncode target) ++ bitEncode (ps.map delimit).flatten)))) = true ↔ _
  simp only [field_delimit, Bool.false_eq_true, ↓reduceIte,
    List.nil_append, List.append_nil, unframeBits_encode, marks_frames,
    singleton_flatten, ones_frames, FramedCNF.normalizeNat_eq_encode_decode]
  change SSVerify.ssCheck
    (encodeSS (List.replicate ps.length 1) (Computability.decodeNat target))
    (List.replicate ps.length true) = true ↔ _
  rw [SSVerify.ssCheck_encode]
  have hpick : SSVerify.pick (List.replicate ps.length 1)
      (List.replicate ps.length true) = List.replicate ps.length 1 :=
    Cslib.Complexity.SSVerifierSum.pick_all _ _ (by simp)
  rw [hpick]
  simp

private def encodeLabelBit (b : Bool) : Bits :=
  [true, true, true, b, true, false]

private def encodeRawLabels : Bits → Bits :=
  blocks [] encodeLabelBit (fun _ => [false])

private theorem encodeLabelPayload (p : Bits) :
    p.flatMap encodeLabelBit ++ [false] = delimit (bitEncode p) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
      change encodeLabelBit b ++ p.flatMap encodeLabelBit ++ [false] =
        delimit (delimit [b] ++ bitEncode p)
      simp [encodeLabelBit, delimit, ih]

private theorem encodeRawLabels_frames (ps : List Bits) :
    encodeRawLabels (ps.map delimit).flatten = bitEncode ps := by
  induction ps with
  | nil =>
      change blocks [] encodeLabelBit (fun _ => [false]) [] = []
      exact blocks_nil _ _ _
  | cons p ps ih =>
      change encodeRawLabels (delimit p ++ (ps.map delimit).flatten) =
        delimit (bitEncode p) ++ bitEncode ps
      rw [encodeRawLabels, blocks_frame]
      simp only [List.nil_append]
      rw [encodeLabelPayload]
      change delimit (bitEncode p) ++
        encodeRawLabels (ps.map delimit).flatten = _
      rw [ih]

private theorem polyEncodeRawLabels : IsPolyTime encodeRawLabels :=
  polyBlocks [] encodeLabelBit (fun _ => [false])

private def shapeBit (_ : Bool) : Bits := [true, false]

private def rawLabelShape : Bits → Bits :=
  blocks [] shapeBit (fun _ => [false])

private theorem shapePayload (p : Bits) :
    p.flatMap shapeBit ++ [false] = delimit (List.replicate p.length false) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
      simp [shapeBit, List.replicate_succ, delimit, ih]

private theorem rawLabelShape_frames (ps : List Bits) :
    rawLabelShape (ps.map delimit).flatten =
      ((ps.map fun p => List.replicate p.length false).map delimit).flatten := by
  induction ps with
  | nil =>
      change blocks [] shapeBit (fun _ => [false]) [] = []
      exact blocks_nil _ _ _
  | cons p ps ih =>
      change rawLabelShape (delimit p ++ (ps.map delimit).flatten) = _
      rw [rawLabelShape, blocks_frame]
      simp only [List.nil_append]
      rw [shapePayload]
      change delimit (List.replicate p.length false) ++
        rawLabelShape (ps.map delimit).flatten = _
      rw [ih]
      rfl

private theorem polyRawLabelShape : IsPolyTime rawLabelShape :=
  polyBlocks [] shapeBit (fun _ => [false])

private def labelTable : Bits → Bits :=
  blocks [] (fun b => [true, b]) (fun _ => [true, true, false])

private theorem labelTablePayload (p : Bits) :
    p.flatMap (fun b => [true, b]) ++ [true, true, false] =
      delimit (p ++ [true]) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, ih]

private theorem labelTable_frames (ps : List Bits) :
    labelTable (ps.map delimit).flatten =
      ((ps.map fun p => p ++ [true]).map delimit).flatten := by
  induction ps with
  | nil =>
      change blocks [] (fun b => [true, b]) (fun _ => [true, true, false]) [] = []
      exact blocks_nil _ _ _
  | cons p ps ih =>
      change labelTable (delimit p ++ (ps.map delimit).flatten) = _
      rw [labelTable, blocks_frame]
      simp only [List.nil_append]
      rw [labelTablePayload]
      change delimit (p ++ [true]) ++ labelTable (ps.map delimit).flatten = _
      rw [ih]
      rfl

private theorem polyLabelTable : IsPolyTime labelTable :=
  polyBlocks [] (fun b => [true, b]) (fun _ => [true, true, false])

private def singletonDomains : Bits → Bits :=
  blocks [] (fun b => [true, true, true, b]) (fun _ => [true, false, false])

private theorem singletonDomainPayload (p : Bits) :
    p.flatMap (fun b => [true, true, true, b]) ++ [true, false, false] =
      delimit (delimit p) := by
  induction p with
  | nil => rfl
  | cons b p ih => simp [delimit, ih]

private theorem singletonDomains_frames (ps : List Bits) :
    singletonDomains (ps.map delimit).flatten =
      ((ps.map fun p => delimit p).map delimit).flatten := by
  induction ps with
  | nil =>
      change blocks [] (fun b => [true, true, true, b])
        (fun _ => [true, false, false]) [] = []
      exact blocks_nil _ _ _
  | cons p ps ih =>
      change singletonDomains (delimit p ++ (ps.map delimit).flatten) = _
      rw [singletonDomains, blocks_frame]
      simp only [List.nil_append]
      rw [singletonDomainPayload]
      change delimit (delimit p) ++ singletonDomains (ps.map delimit).flatten = _
      rw [ih]
      rfl

private theorem polySingletonDomains : IsPolyTime singletonDomains :=
  polyBlocks [] (fun b => [true, true, true, b]) (fun _ => [true, false, false])

private abbrev EdgeState := Bool × Bool × Bool

private def edgeProjectionStep (second : Bool) (q : EdgeState) (b : Bool) :
    EdgeState × Bits :=
  if q.1 then
    if q.2.1 then
      ((false, if q.2.2 then true else b, if q.2.2 then false else b),
        if second then [] else [b])
    else ((false, false, false), if second then [true, b] else [])
  else if b then ((true, q.2.1, q.2.2), [])
  else ((false, true, false), if second then [false] else [])

private def edgeProjection (second : Bool) : Bits → Bits :=
  scan (edgeProjectionStep second) (fun _ => []) (false, true, false)

private theorem edgeProjectionFirst_frame (u v rest : Bits) :
    edgeProjection false (delimit (delimit u ++ v) ++ rest) =
      delimit u ++ edgeProjection false rest := by
  induction u with
  | nil =>
      induction v with
      | nil => rfl
      | cons b v ih =>
          simp [edgeProjection, scan, edgeProjectionStep, delimit] at ih ⊢
          exact ih
  | cons b u ih =>
      simp [edgeProjection, scan, edgeProjectionStep, delimit] at ih ⊢
      exact ih

private theorem edgeProjectionSecond_frame (u v rest : Bits) :
    edgeProjection true (delimit (delimit u ++ v) ++ rest) =
      delimit v ++ edgeProjection true rest := by
  induction u with
  | nil =>
      induction v with
      | nil => rfl
      | cons b v ih =>
          simp [edgeProjection, scan, edgeProjectionStep, delimit] at ih ⊢
          exact ih
  | cons b u ih =>
      simp [edgeProjection, scan, edgeProjectionStep, delimit] at ih ⊢
      exact ih

private theorem edgeProjection_encode (second : Bool) (es : List (ℕ × ℕ)) :
    edgeProjection second (bitEncode es) =
      bitEncode (es.map fun e => if second then e.2 else e.1) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      rcases e with ⟨u, v⟩
      change edgeProjection second
        (delimit (delimit (Computability.encodeNat u) ++ Computability.encodeNat v) ++
          bitEncode es) = _
      cases second
      · rw [edgeProjectionFirst_frame, ih]
        rfl
      · rw [edgeProjectionSecond_frame, ih]
        rfl

private theorem polyEdgeProjection (second : Bool) :
    IsPolyTime (edgeProjection second) :=
  polyScan (edgeProjectionStep second) (fun _ => []) (false, true, false)

private abbrev RecordState := Bool × Fin 3 × Bool

private def nextField (k : Fin 3) : Fin 3 :=
  if h : k.val + 1 < 3 then ⟨k.val + 1, h⟩ else 2

private def recordFieldStep (target : Fin 2) (q : RecordState) (b : Bool) :
    RecordState × Bits :=
  if q.1 then
    let emit := if q.2.1.val = target.val then [b] else []
    if q.2.1 = 2 then ((false, 2, false), [])
    else if q.2.2 then ((false, q.2.1, false), emit)
    else if b then ((false, q.2.1, true), emit)
    else ((false, nextField q.2.1, false), emit)
  else if b then ((true, q.2.1, q.2.2), [])
  else ((false, 0, false), [])

private def recordField (target : Fin 2) : Bits → Bits :=
  scan (recordFieldStep target) (fun _ => []) (false, 0, false)

private theorem recordFieldFirst_frame (u v tail rest : Bits) :
    recordField 0 (delimit (delimit u ++ delimit v ++ tail) ++ rest) =
      delimit u ++ recordField 0 rest := by
  induction u with
  | nil =>
      induction v with
      | nil =>
          induction tail with
          | nil => rfl
          | cons b tail ih =>
              simp only [Fin.isValue, List.append_assoc] at ih ⊢
              exact ih
      | cons b v ih =>
          simp only [Fin.isValue, List.append_assoc] at ih ⊢
          exact ih
  | cons b u ih =>
      simp [recordField, scan, recordFieldStep, delimit] at ih ⊢
      exact ih

private theorem recordFieldSecond_frame (u v tail rest : Bits) :
    recordField 1 (delimit (delimit u ++ delimit v ++ tail) ++ rest) =
      delimit v ++ recordField 1 rest := by
  induction u with
  | nil =>
      induction v with
      | nil =>
          induction tail with
          | nil => rfl
          | cons b tail ih =>
              simp only [Fin.isValue, List.append_assoc] at ih ⊢
              exact ih
      | cons b v ih =>
          simp [recordField, scan, recordFieldStep, nextField, delimit] at ih ⊢
          exact ih
  | cons b u ih =>
      simp only [Fin.isValue, List.append_assoc] at ih ⊢
      exact ih

private abbrev Constraint := ℕ × (ℕ × List (ℕ × ℕ))

private theorem recordField_encode (target : Fin 2) (cs : List Constraint) :
    recordField target (bitEncode cs) =
      bitEncode (cs.map fun c => if target = 0 then c.1 else c.2.1) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      rcases c with ⟨u, v, r⟩
      change recordField target
        (delimit (delimit (bitEncode u) ++ bitEncode (v, r)) ++ bitEncode cs) = _
      change recordField target
        (delimit (delimit (Computability.encodeNat u) ++
          (delimit (Computability.encodeNat v) ++ bitEncode r)) ++ bitEncode cs) = _
      fin_cases target
      · rw [← List.append_assoc (delimit (Computability.encodeNat u))]
        change recordField 0
          (delimit (delimit (Computability.encodeNat u) ++
            delimit (Computability.encodeNat v) ++ bitEncode r) ++ bitEncode cs) =
          delimit (Computability.encodeNat u) ++
            bitEncode (cs.map fun c => c.1)
        rw [recordFieldFirst_frame]
        have ih0 : recordField 0 (bitEncode cs) =
            bitEncode (cs.map fun c => c.1) := by simpa using ih
        rw [ih0]
      · rw [← List.append_assoc (delimit (Computability.encodeNat u))]
        change recordField 1
          (delimit (delimit (Computability.encodeNat u) ++
            delimit (Computability.encodeNat v) ++ bitEncode r) ++ bitEncode cs) =
          delimit (Computability.encodeNat v) ++
            bitEncode (cs.map fun c => c.2.1)
        rw [recordFieldSecond_frame]
        have ih1 : recordField 1 (bitEncode cs) =
            bitEncode (cs.map fun c => c.2.1) := by simpa using ih
        rw [ih1]

private theorem polyRecordField (target : Fin 2) : IsPolyTime (recordField target) :=
  polyScan (recordFieldStep target) (fun _ => []) (false, 0, false)

private def recordRelationsStep (q : RecordState) (b : Bool) : RecordState × Bits :=
  if q.1 then
    let emit := if q.2.1 = 2 then [b] else []
    if q.2.1 = 2 then ((false, 2, false), emit)
    else if q.2.2 then ((false, q.2.1, false), emit)
    else if b then ((false, q.2.1, true), emit)
    else ((false, nextField q.2.1, false), emit)
  else if b then ((true, q.2.1, q.2.2), [])
  else ((false, 0, false), [])

private def recordRelations : Bits → Bits :=
  scan recordRelationsStep (fun _ => []) (false, 0, false)

private theorem recordRelations_frame (u v tail rest : Bits) :
    recordRelations (delimit (delimit u ++ delimit v ++ tail) ++ rest) =
      tail ++ recordRelations rest := by
  induction u with
  | nil =>
      induction v with
      | nil =>
          induction tail with
          | nil => rfl
          | cons b tail ih =>
              simp [recordRelations, scan, recordRelationsStep, nextField, delimit] at ih ⊢
              exact ih
      | cons b v ih =>
          simp only [List.append_assoc] at ih ⊢
          exact ih
  | cons b u ih =>
      simp only [List.append_assoc] at ih ⊢
      exact ih

private theorem bitEncode_list_append {α : Type*} [BitstringEncoding α]
    (xs ys : List α) : bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change ((((xs ++ ys).map bitEncode).map delimit).flatten) =
    ((xs.map bitEncode).map delimit).flatten ++
      ((ys.map bitEncode).map delimit).flatten
  rw [List.map_append, List.map_append, List.flatten_append]

private theorem marks_bitEncode {α : Type*} [BitstringEncoding α]
    (xs : List α) (mark : Bits) :
    marks mark (bitEncode xs) = (List.replicate xs.length mark).flatten := by
  change marks mark ((xs.map bitEncode).map delimit).flatten = _
  simpa only [List.length_map] using marks_frames (xs.map bitEncode) mark

private theorem recordRelations_encode (cs : List Constraint) :
    recordRelations (bitEncode cs) = bitEncode (cs.flatMap fun c => c.2.2) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      rcases c with ⟨u, v, r⟩
      change recordRelations
        (delimit (delimit (bitEncode u) ++ bitEncode (v, r)) ++ bitEncode cs) = _
      change recordRelations
        (delimit (delimit (Computability.encodeNat u) ++
          (delimit (Computability.encodeNat v) ++ bitEncode r)) ++ bitEncode cs) = _
      rw [← List.append_assoc (delimit (Computability.encodeNat u))]
      change recordRelations
        (delimit (delimit (Computability.encodeNat u) ++
          delimit (Computability.encodeNat v) ++ bitEncode r) ++ bitEncode cs) =
        bitEncode (r ++ cs.flatMap fun c => c.2.2)
      rw [recordRelations_frame, bitEncode_list_append, ih]

private theorem polyRecordRelations : IsPolyTime recordRelations :=
  polyScan recordRelationsStep (fun _ => []) (false, 0, false)

private def constraintEdgesStep (q : RecordState) (b : Bool) : RecordState × Bits :=
  if q.1 then
    let emit :=
      if q.2.1 = 0 then [true, b]
      else if q.2.1 = 1 && q.2.2 then [true, b]
      else []
    if q.2.1 = 2 then ((false, 2, false), emit)
    else if q.2.2 then ((false, q.2.1, false), emit)
    else if b then ((false, q.2.1, true), emit)
    else ((false, nextField q.2.1, false), emit)
  else if b then ((true, q.2.1, q.2.2), [])
  else ((false, 0, false), [false])

private def constraintEdges : Bits → Bits :=
  scan constraintEdgesStep (fun _ => []) (false, 0, false)

private theorem constraintEdges_frame (u v tail rest : Bits) :
    constraintEdges (delimit (delimit u ++ delimit v ++ tail) ++ rest) =
      delimit (delimit u ++ v) ++ constraintEdges rest := by
  induction u with
  | nil =>
      induction v with
      | nil =>
          induction tail with
          | nil => rfl
          | cons b tail ih =>
              simp only [List.append_assoc, List.append_nil] at ih ⊢
              exact ih
      | cons b v ih =>
          simp [constraintEdges, scan, constraintEdgesStep, nextField, delimit] at ih ⊢
          exact ih
  | cons b u ih =>
      simp [constraintEdges, scan, constraintEdgesStep, delimit] at ih ⊢
      exact ih

private theorem constraintEdges_encode (cs : List Constraint) :
    constraintEdges (bitEncode cs) = bitEncode (cs.map fun c => (c.1, c.2.1)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      rcases c with ⟨u, v, r⟩
      rw [show bitEncode ((u, v, r) :: cs) =
        delimit (bitEncode (u, v, r)) ++ bitEncode cs by rfl]
      rw [show bitEncode (((u, v, r) :: cs).map fun c => (c.1, c.2.1)) =
        delimit (bitEncode (u, v)) ++ bitEncode (cs.map fun c => (c.1, c.2.1)) by rfl]
      rw [show bitEncode (u, v, r) = delimit (Computability.encodeNat u) ++
        (delimit (Computability.encodeNat v) ++ bitEncode r) by rfl]
      rw [show bitEncode (u, v) =
        delimit (Computability.encodeNat u) ++ Computability.encodeNat v by rfl]
      rw [← List.append_assoc (delimit (Computability.encodeNat u))]
      rw [constraintEdges_frame, ih]

private theorem polyConstraintEdges : IsPolyTime constraintEdges :=
  polyScan constraintEdgesStep (fun _ => []) (false, 0, false)

private def relationCountCheck (cs : Bits) : Bool :=
  rawEq (marks [true] cs, marks [true] (recordRelations cs))

private theorem relationCountCheck_encode (cs : List Constraint) :
    relationCountCheck (bitEncode cs) = true ↔
      cs.length = (cs.flatMap fun c => c.2.2).length := by
  rw [relationCountCheck, rawEq_iff, recordRelations_encode,
    marks_bitEncode, marks_bitEncode]
  simp

private theorem polyRelationCountCheck : IsPolyTime relationCountCheck := by
  have hleft : IsPolyTime fun cs : Bits => marks [true] cs :=
    polyBlocks [] (fun _ => []) (fun _ => [true])
  have hright : IsPolyTime fun cs : Bits => marks [true] (recordRelations cs) :=
    polyRecordRelations.comp (polyBlocks [] (fun _ => []) (fun _ => [true]))
  exact (polyPair hleft hright).comp polyRawEq

private def encodeRawBitsStep (_ : Unit) (b : Bool) : Unit × Bits :=
  ((), [true, b, false])

private def encodeRawBits : Bits → Bits :=
  scan encodeRawBitsStep (fun _ => []) ()

private theorem encodeRawBits_eq (x : Bits) : encodeRawBits x = bitEncode x := by
  induction x with
  | nil => rfl
  | cons b x ih =>
      change [true, b, false] ++ encodeRawBits x = delimit [b] ++ bitEncode x
      rw [ih]
      rfl

private theorem polyEncodeRawBits : IsPolyTime encodeRawBits :=
  polyScan encodeRawBitsStep (fun _ => []) ()

private def inputRaw (s : Bits) : Bits :=
  unframeBits (field true false s)

private def witnessRaw (s : Bits) : Bits :=
  unframeBits (field false true s)

private theorem polyInputRaw : IsPolyTime inputRaw :=
  (polyField true false).comp (polyBlocks [] (fun b => [b]) (fun _ => []))

private theorem polyWitnessRaw : IsPolyTime witnessRaw :=
  (polyField false true).comp (polyBlocks [] (fun b => [b]) (fun _ => []))

private def inputNat (s : Bits) : Bits := field true false (inputRaw s)
private def inputRest₁ (s : Bits) : Bits := field false true (inputRaw s)
private def inputEdges (s : Bits) : Bits := field true false (inputRest₁ s)
private def inputRest₂ (s : Bits) : Bits := field false true (inputRest₁ s)
private def inputLabels (s : Bits) : Bits := field true false (inputRest₂ s)
private def inputQueryEnc (s : Bits) : Bits := field false true (inputRest₂ s)
private def inputQuery (s : Bits) : Bits := unframeBits (inputQueryEnc s)

private theorem polyInputNat : IsPolyTime inputNat := polyInputRaw.comp (polyField true false)
private theorem polyInputRest₁ : IsPolyTime inputRest₁ := polyInputRaw.comp (polyField false true)
private theorem polyInputEdges : IsPolyTime inputEdges := polyInputRest₁.comp (polyField true false)
private theorem polyInputRest₂ : IsPolyTime inputRest₂ := polyInputRest₁.comp (polyField false true)
private theorem polyInputLabels : IsPolyTime inputLabels :=
  polyInputRest₂.comp (polyField true false)
private theorem polyInputQueryEnc : IsPolyTime inputQueryEnc :=
  polyInputRest₂.comp (polyField false true)
private theorem polyInputQuery : IsPolyTime inputQuery :=
  polyInputQueryEnc.comp (polyBlocks [] (fun b => [b]) (fun _ => []))

private def witRest₁ (s : Bits) := field false true (witnessRaw s)
private def witOrig (s : Bits) := unframeBits (field true false (witnessRaw s))
private def witRest₂ (s : Bits) := field false true (witRest₁ s)
private def witTau (s : Bits) := unframeBits (field true false (witRest₁ s))
private def witRest₃ (s : Bits) := field false true (witRest₂ s)
private def witEdgeBounds (s : Bits) := unframeBits (field true false (witRest₂ s))
private def witRest₄ (s : Bits) := field false true (witRest₃ s)
private def witVertices (s : Bits) := unframeBits (field true false (witRest₃ s))
private def witRest₅ (s : Bits) := field false true (witRest₄ s)
private def witJointU (s : Bits) := unframeBits (field true false (witRest₄ s))
private def witRest₆ (s : Bits) := field false true (witRest₅ s)
private def witJointV (s : Bits) := unframeBits (field true false (witRest₅ s))
private def witRest₇ (s : Bits) := field false true (witRest₆ s)
private def witLast (s : Bits) := unframeBits (field true false (witRest₆ s))
private def witFirst (s : Bits) := unframeBits (witRest₇ s)

private theorem polyWitRest₁ : IsPolyTime witRest₁ :=
  polyWitnessRaw.comp (polyField false true)
private theorem polyWitOrig : IsPolyTime witOrig :=
  (polyWitnessRaw.comp (polyField true false)).comp
    (polyBlocks [] (fun b => [b]) (fun _ => []))
private theorem polyWitRest₂ : IsPolyTime witRest₂ :=
  polyWitRest₁.comp (polyField false true)
private theorem polyWitTau : IsPolyTime witTau :=
  (polyWitRest₁.comp (polyField true false)).comp
    (polyBlocks [] (fun b => [b]) (fun _ => []))
private theorem polyWitRest₃ : IsPolyTime witRest₃ :=
  polyWitRest₂.comp (polyField false true)
private theorem polyWitEdgeBounds : IsPolyTime witEdgeBounds :=
  (polyWitRest₂.comp (polyField true false)).comp
    (polyBlocks [] (fun b => [b]) (fun _ => []))
private theorem polyWitRest₄ : IsPolyTime witRest₄ :=
  polyWitRest₃.comp (polyField false true)
private theorem polyWitVertices : IsPolyTime witVertices :=
  (polyWitRest₃.comp (polyField true false)).comp
    (polyBlocks [] (fun b => [b]) (fun _ => []))
private theorem polyWitRest₅ : IsPolyTime witRest₅ :=
  polyWitRest₄.comp (polyField false true)
private theorem polyWitJointU : IsPolyTime witJointU :=
  (polyWitRest₄.comp (polyField true false)).comp
    (polyBlocks [] (fun b => [b]) (fun _ => []))
private theorem polyWitRest₆ : IsPolyTime witRest₆ :=
  polyWitRest₅.comp (polyField false true)
private theorem polyWitJointV : IsPolyTime witJointV :=
  (polyWitRest₅.comp (polyField true false)).comp
    (polyBlocks [] (fun b => [b]) (fun _ => []))
private theorem polyWitRest₇ : IsPolyTime witRest₇ :=
  polyWitRest₆.comp (polyField false true)
private theorem polyWitLast : IsPolyTime witLast :=
  (polyWitRest₆.comp (polyField true false)).comp
    (polyBlocks [] (fun b => [b]) (fun _ => []))
private theorem polyWitFirst : IsPolyTime witFirst :=
  polyWitRest₇.comp (polyBlocks [] (fun b => [b]) (fun _ => []))

private def rebuildInput (s : Bits) : Bits :=
  delimit (inputNat s) ++ (delimit (inputEdges s) ++
    (delimit (inputLabels s) ++ inputQueryEnc s))

private def rebuildWitness (s : Bits) : Bits :=
  delimit (encodeRawBits (witOrig s)) ++
    (delimit (encodeRawBits (witTau s)) ++
      (delimit (encodeRawBits (witEdgeBounds s)) ++
        (delimit (encodeRawBits (witVertices s)) ++
          (delimit (encodeRawBits (witJointU s)) ++
            (delimit (encodeRawBits (witJointV s)) ++
              (delimit (encodeRawBits (witLast s)) ++ encodeRawBits (witFirst s)))))))

private def zeroDomains (s : Bits) : Bits :=
  marks (delimit [false]) (witOrig s)

private def zeroAssignment (s : Bits) : Bits :=
  marks [false] (witOrig s)

private def cspInstance (domains constraints : Bits) : Bits :=
  delimit domains ++ constraints

private def edgeBoundCsp (s : Bits) : Bool :=
  CspVerify.cspCheck (cspInstance (zeroDomains s) (witEdgeBounds s))
    (zeroAssignment s)

private def labelAssignment (s : Bits) : Bits := labelTable (witTau s)
private def labelDomains (s : Bits) : Bits := singletonDomains (labelAssignment s)

private def labelCsp (s : Bits) : Bool :=
  CspVerify.cspCheck (cspInstance (labelDomains s) (witVertices s))
    (labelAssignment s)

private def endpointAssignment (right : Bool) (s : Bits) : Bits :=
  edgeProjection right (inputEdges s)

private def endpointDomains (right : Bool) (s : Bits) : Bits :=
  singletonDomains (endpointAssignment right s)

private def endpointCsp (right : Bool) (s : Bits) : Bool :=
  CspVerify.cspCheck
    (cspInstance (endpointDomains right s) (if right then witJointV s else witJointU s))
    (endpointAssignment right s)

private theorem polyZeroDomains : IsPolyTime zeroDomains :=
  polyWitOrig.comp (polyBlocks [] (fun _ => []) (fun _ => delimit [false]))

private theorem polyZeroAssignment : IsPolyTime zeroAssignment :=
  polyWitOrig.comp (polyBlocks [] (fun _ => []) (fun _ => [false]))

private theorem polyCspInstance {d c : Bits → Bits} (hd : IsPolyTime d)
    (hc : IsPolyTime c) : IsPolyTime fun s => cspInstance (d s) (c s) :=
  polyAppend (hd.comp polyDelimit) hc

private theorem polyEdgeBoundCsp : IsPolyTime edgeBoundCsp :=
  (polyPair (polyCspInstance polyZeroDomains polyWitEdgeBounds)
    polyZeroAssignment).comp isPolyTime_cspCheck

private theorem polyLabelAssignment : IsPolyTime labelAssignment :=
  polyWitTau.comp polyLabelTable

private theorem polyLabelDomains : IsPolyTime labelDomains :=
  polyLabelAssignment.comp polySingletonDomains

private theorem polyLabelCsp : IsPolyTime labelCsp :=
  (polyPair (polyCspInstance polyLabelDomains polyWitVertices)
    polyLabelAssignment).comp isPolyTime_cspCheck

private theorem polyEndpointAssignment (right : Bool) :
    IsPolyTime (endpointAssignment right) :=
  polyInputEdges.comp (polyEdgeProjection right)

private theorem polyEndpointDomains (right : Bool) :
    IsPolyTime (endpointDomains right) :=
  (polyEndpointAssignment right).comp polySingletonDomains

private theorem polyEndpointCsp (right : Bool) : IsPolyTime (endpointCsp right) := by
  have hc : IsPolyTime fun s => if right then witJointV s else witJointU s := by
    cases right
    · simpa using polyWitJointU
    · simpa using polyWitJointV
  exact (polyPair (polyCspInstance (polyEndpointDomains right) hc)
    (polyEndpointAssignment right)).comp isPolyTime_cspCheck

private def edgeRoundTripCheck (s : Bits) : Bool :=
  rawEq (inputEdges s, constraintEdges (witEdgeBounds s))

private def edgeProjectionCheck (s : Bits) : Bool :=
  rawEq (recordField 0 (witEdgeBounds s), edgeProjection false (inputEdges s)) &&
    rawEq (recordField 1 (witEdgeBounds s), edgeProjection true (inputEdges s))

private def jointIndexCheck (s : Bits) : Bool :=
  rawEq (recordField 0 (witJointU s), recordField 0 (witJointV s))

private theorem polyEdgeRoundTripCheck : IsPolyTime edgeRoundTripCheck :=
  (polyPair polyInputEdges (polyWitEdgeBounds.comp polyConstraintEdges)).comp polyRawEq

private theorem polyEdgeProjectionCheck : IsPolyTime edgeProjectionCheck := by
  have hleft : IsPolyTime fun s =>
      rawEq (recordField 0 (witEdgeBounds s), edgeProjection false (inputEdges s)) :=
    (polyPair (polyWitEdgeBounds.comp (polyRecordField 0))
      (polyInputEdges.comp (polyEdgeProjection false))).comp polyRawEq
  have hright : IsPolyTime fun s =>
      rawEq (recordField 1 (witEdgeBounds s), edgeProjection true (inputEdges s)) :=
    (polyPair (polyWitEdgeBounds.comp (polyRecordField 1))
      (polyInputEdges.comp (polyEdgeProjection true))).comp polyRawEq
  exact IsPolyTime.combine Bool.and hleft hright

private theorem polyJointIndexCheck : IsPolyTime jointIndexCheck :=
  (polyPair (polyWitJointU.comp (polyRecordField 0))
    (polyWitJointV.comp (polyRecordField 0))).comp polyRawEq

private abbrev DropState := Bool × Option Bool

private def dropCodeStep (q : DropState) (b : Bool) : DropState × Bits :=
  if q.1 then ((false, some b), q.2.toList)
  else if b then ((true, q.2), []) else ((false, none), [])

private def dropCodeLast : Bits → Bits :=
  scan dropCodeStep (fun _ => []) (false, none)

private theorem dropCode_pending (b : Bool) (p rest : Bits) :
    scan dropCodeStep (fun _ => []) (false, some b) (delimit p ++ rest) =
      (b :: p).dropLast ++ dropCodeLast rest := by
  induction p generalizing b with
  | nil => rfl
  | cons c p ih =>
      simp [scan, dropCodeStep, delimit]
      rw [ih c]

private theorem dropCode_frame (p rest : Bits) :
    dropCodeLast (delimit p ++ rest) = p.dropLast ++ dropCodeLast rest := by
  cases p with
  | nil => rfl
  | cons b p =>
      change scan dropCodeStep (fun _ => []) (false, none)
        (delimit (b :: p) ++ rest) = _
      simp only [delimit, List.cons_append, scan, dropCodeStep, Bool.false_eq_true,
        ↓reduceIte, Option.toList_none, List.nil_append]
      exact dropCode_pending b p rest

private theorem dropCode_frames (ps : List Bits) :
    dropCodeLast (ps.map delimit).flatten = (ps.map List.dropLast).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      rw [List.map_cons, List.flatten_cons, dropCode_frame, ih]
      rfl

private theorem polyDropCodeLast : IsPolyTime dropCodeLast :=
  polyScan dropCodeStep (fun _ => []) (false, none)

private def codeFlags : Bits → Bits :=
  blocks [] (fun _ => []) (fun last => [decide (last = some true)])

private theorem codeFlags_frames (ps : List Bits) :
    codeFlags (ps.map delimit).flatten = ps.map fun p => decide (p.getLast? = some true) := by
  induction ps with
  | nil =>
      change blocks [] (fun _ => [])
        (fun last => [decide (last = some true)]) [] = []
      exact blocks_nil _ _ _
  | cons p ps ih =>
      change codeFlags (delimit p ++ (ps.map delimit).flatten) = _
      rw [codeFlags, blocks_frame]
      have hempty : p.flatMap (fun _ => ([] : Bits)) = [] := by
        induction p <;> simp_all
      rw [hempty]
      change [decide (p.getLast? = some true)] ++ codeFlags (ps.map delimit).flatten = _
      rw [ih]
      rfl

private def allTrueStep (ok b : Bool) : Bool × Bits := (ok && b, [])

private theorem allTrueScan (x : Bits) (ok : Bool) :
    scan allTrueStep (fun b => [b]) ok x = [ok && x.all id] := by
  induction x generalizing ok with
  | nil => simp [scan]
  | cons b x ih => simp [scan, allTrueStep, ih, Bool.and_assoc]

private def validCodes (x : Bits) : Bool :=
  (scan allTrueStep (fun b => [b]) true (codeFlags x)).headD false

private theorem validCodes_frames (ps : List Bits) :
    validCodes (ps.map delimit).flatten = true ↔ ∀ p ∈ ps, p.getLast? = some true := by
  simp [validCodes, allTrueScan, codeFlags_frames, List.all_eq_true]

private theorem polyValidCodes : IsPolyTime validCodes := by
  have hflags : IsPolyTime codeFlags :=
    polyBlocks [] (fun _ => []) (fun last => [decide (last = some true)])
  have hhead : IsPolyTime fun x : Bits => x.headD false :=
    (isPolyTime_dup).comp (isPolyTime_heads fun b _ => b)
  exact (hflags.comp (polyScan allTrueStep (fun b => [b]) true)).comp hhead

private def vertexCodes (s : Bits) : Bits :=
  edgeProjection false (recordRelations (witVertices s))

private def jointValues (right : Bool) (s : Bits) : Bits :=
  edgeProjection false (recordRelations (if right then witJointV s else witJointU s))

private def spellingCheck (s : Bits) : Bool :=
  validCodes (vertexCodes s) && rawEq (dropCodeLast (vertexCodes s), inputQuery s)

private def continuityCheck (s : Bits) : Bool :=
  rawEq (jointValues false s ++ delimit (witLast s), recordField 0 (witVertices s)) &&
    rawEq (delimit (witFirst s) ++ jointValues true s, recordField 0 (witVertices s))

private theorem polyVertexCodes : IsPolyTime vertexCodes :=
  (polyWitVertices.comp polyRecordRelations).comp (polyEdgeProjection false)

private theorem polyJointValues (right : Bool) : IsPolyTime (jointValues right) := by
  have h : IsPolyTime fun s => if right then witJointV s else witJointU s := by
    cases right
    · simpa using polyWitJointU
    · simpa using polyWitJointV
  exact (h.comp polyRecordRelations).comp (polyEdgeProjection false)

private theorem polySpellingCheck : IsPolyTime spellingCheck := by
  have hv := polyVertexCodes.comp polyValidCodes
  have he : IsPolyTime fun s => rawEq (dropCodeLast (vertexCodes s), inputQuery s) :=
    (polyPair (polyVertexCodes.comp polyDropCodeLast) polyInputQuery).comp polyRawEq
  exact IsPolyTime.combine Bool.and hv he

private theorem polyContinuityCheck : IsPolyTime continuityCheck := by
  have ha : IsPolyTime fun s => jointValues false s ++ delimit (witLast s) :=
    polyAppend (polyJointValues false) (polyWitLast.comp polyDelimit)
  have hb : IsPolyTime fun s => delimit (witFirst s) ++ jointValues true s :=
    polyAppend (polyWitFirst.comp polyDelimit) (polyJointValues true)
  have hc : IsPolyTime fun s => recordField 0 (witVertices s) :=
    polyWitVertices.comp (polyRecordField 0)
  have hleft : IsPolyTime fun s =>
      rawEq (jointValues false s ++ delimit (witLast s), recordField 0 (witVertices s)) :=
    (polyPair ha hc).comp polyRawEq
  have hright : IsPolyTime fun s =>
      rawEq (delimit (witFirst s) ++ jointValues true s, recordField 0 (witVertices s)) :=
    (polyPair hb hc).comp polyRawEq
  exact IsPolyTime.combine Bool.and hleft hright

private abbrev EdgeSyntaxState := Bool × Bool × Bool × Bool

private def edgeSyntaxStep (q : EdgeSyntaxState) (b : Bool) : EdgeSyntaxState × Bits :=
  if q.1 then
    if q.2.1 then
      ((false, if q.2.2.1 then true else b, if q.2.2.1 then false else b, q.2.2.2), [])
    else ((false, false, false, q.2.2.2), [])
  else if b then ((true, q.2.1, q.2.2.1, q.2.2.2), [])
  else ((false, true, false, q.2.2.2 && !q.2.1 && !q.2.2.1), [])

private def edgeSyntax (x : Bits) : Bool :=
  (scan edgeSyntaxStep
    (fun q => [q.2.2.2 && !q.1 && q.2.1 && !q.2.2.1])
    (false, true, false, true) x).headD false

private theorem edgeSyntax_frame (u v rest : Bits) :
    edgeSyntax (delimit (delimit u ++ v) ++ rest) = edgeSyntax rest := by
  induction u with
  | nil =>
      induction v with
      | nil => rfl
      | cons b v ih =>
          simp [edgeSyntax, scan, edgeSyntaxStep, delimit] at ih ⊢
          exact ih
  | cons b u ih =>
      simp [edgeSyntax, scan, edgeSyntaxStep, delimit] at ih ⊢
      exact ih

private theorem edgeSyntax_encode (es : List (ℕ × ℕ)) : edgeSyntax (bitEncode es) = true := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      rcases e with ⟨u, v⟩
      change edgeSyntax
        (delimit (delimit (Computability.encodeNat u) ++ Computability.encodeNat v) ++
          bitEncode es) = true
      rw [edgeSyntax_frame, ih]

private theorem polyEdgeSyntax : IsPolyTime edgeSyntax := by
  have hhead : IsPolyTime fun x : Bits => x.headD false :=
    (isPolyTime_dup).comp (isPolyTime_heads fun b _ => b)
  exact (polyScan edgeSyntaxStep
    (fun q => [q.2.2.2 && !q.1 && q.2.1 && !q.2.2.1])
    (false, true, false, true)).comp hhead

private def syntaxChecks (s : Bits) : Bool :=
  rawEq (inputRaw s, rebuildInput s) &&
    rawEq (witnessRaw s, rebuildWitness s) &&
    rawEq (inputLabels s, encodeRawLabels (witOrig s)) &&
    rawEq (inputQueryEnc s, encodeRawBits (inputQuery s)) &&
    (undelimitBlocks (witOrig s)).isSome &&
    (undelimitBlocks (witTau s)).isSome && edgeSyntax (inputEdges s)

private def sizeShapeChecks (s : Bits) : Bool :=
  countGuard (inputNat s, witOrig s) &&
    rawEq (rawLabelShape (witOrig s), rawLabelShape (witTau s))

private def relationChecks (s : Bits) : Bool :=
  relationCountCheck (witVertices s) && relationCountCheck (witJointU s) &&
    relationCountCheck (witJointV s)

private def emptyPathCheck (s : Bits) : Bool :=
  (witVertices s).isEmpty && (witJointU s).isEmpty &&
    (witJointV s).isEmpty && (inputQuery s).isEmpty

private def nonemptyPathCheck (s : Bits) : Bool :=
  spellingCheck s && continuityCheck s

private def pathCheck (s : Bits) : Bool :=
  emptyPathCheck s || nonemptyPathCheck s

private def verifyRaw (s : Bits) : Bool :=
  syntaxChecks s && sizeShapeChecks s && edgeBoundCsp s && edgeRoundTripCheck s &&
    edgeProjectionCheck s && labelCsp s && endpointCsp false s && endpointCsp true s &&
    jointIndexCheck s && relationChecks s && pathCheck s

private theorem polyRebuildInput : IsPolyTime rebuildInput :=
  polyAppend (polyInputNat.comp polyDelimit)
    (polyAppend (polyInputEdges.comp polyDelimit)
      (polyAppend (polyInputLabels.comp polyDelimit) polyInputQueryEnc))

private theorem polyRebuildWitness : IsPolyTime rebuildWitness :=
  polyAppend ((polyWitOrig.comp polyEncodeRawBits).comp polyDelimit)
    (polyAppend ((polyWitTau.comp polyEncodeRawBits).comp polyDelimit)
      (polyAppend ((polyWitEdgeBounds.comp polyEncodeRawBits).comp polyDelimit)
        (polyAppend ((polyWitVertices.comp polyEncodeRawBits).comp polyDelimit)
          (polyAppend ((polyWitJointU.comp polyEncodeRawBits).comp polyDelimit)
            (polyAppend ((polyWitJointV.comp polyEncodeRawBits).comp polyDelimit)
              (polyAppend ((polyWitLast.comp polyEncodeRawBits).comp polyDelimit)
                (polyWitFirst.comp polyEncodeRawBits)))))))

private theorem polySyntaxChecks : IsPolyTime syntaxChecks := by
  have hi : IsPolyTime fun s => rawEq (inputRaw s, rebuildInput s) :=
    (polyPair polyInputRaw polyRebuildInput).comp polyRawEq
  have hw : IsPolyTime fun s => rawEq (witnessRaw s, rebuildWitness s) :=
    (polyPair polyWitnessRaw polyRebuildWitness).comp polyRawEq
  have hl : IsPolyTime fun s => rawEq (inputLabels s, encodeRawLabels (witOrig s)) :=
    (polyPair polyInputLabels (polyWitOrig.comp polyEncodeRawLabels)).comp polyRawEq
  have hq : IsPolyTime fun s => rawEq (inputQueryEnc s, encodeRawBits (inputQuery s)) :=
    (polyPair polyInputQueryEnc (polyInputQuery.comp polyEncodeRawBits)).comp polyRawEq
  have ho : IsPolyTime fun s => (undelimitBlocks (witOrig s)).isSome :=
    polyWitOrig.comp polyUndelimitBlocksIsSome
  have ht : IsPolyTime fun s => (undelimitBlocks (witTau s)).isSome :=
    polyWitTau.comp polyUndelimitBlocksIsSome
  exact IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (IsPolyTime.combine Bool.and (IsPolyTime.combine Bool.and hi hw) hl) hq) ho) ht)
    (polyInputEdges.comp polyEdgeSyntax)

private theorem polySizeShapeChecks : IsPolyTime sizeShapeChecks := by
  have hc : IsPolyTime fun s => countGuard (inputNat s, witOrig s) :=
    (polyPair polyInputNat polyWitOrig).comp polyCountGuard
  have hs : IsPolyTime fun s =>
      rawEq (rawLabelShape (witOrig s), rawLabelShape (witTau s)) :=
    (polyPair (polyWitOrig.comp polyRawLabelShape)
      (polyWitTau.comp polyRawLabelShape)).comp polyRawEq
  exact IsPolyTime.combine Bool.and hc hs

private theorem polyRelationChecks : IsPolyTime relationChecks :=
  IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (polyWitVertices.comp polyRelationCountCheck)
      (polyWitJointU.comp polyRelationCountCheck))
    (polyWitJointV.comp polyRelationCountCheck)

private theorem polyIsEmpty : IsPolyTime (List.isEmpty : Bits → Bool) := by
  let step (_ _ : Bool) : Bool × Bits := (false, [])
  have he (x : Bits) (q : Bool) :
      scan step (fun b => [b]) q x = [q && x.isEmpty] := by
    induction x generalizing q with
    | nil => simp [scan]
    | cons b x ih => simp [scan, step, ih]
  have hh : IsPolyTime fun x : Bits => x.headD false :=
    (isPolyTime_dup).comp (isPolyTime_heads fun b _ => b)
  have ht := (polyScan step (fun b => [b]) true).comp hh
  simpa only [Function.comp_def, he, Bool.true_and, List.headD_cons] using ht

private theorem polyEmptyPathCheck : IsPolyTime emptyPathCheck :=
  IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (polyWitVertices.comp polyIsEmpty)
        (polyWitJointU.comp polyIsEmpty))
      (polyWitJointV.comp polyIsEmpty))
    (polyInputQuery.comp polyIsEmpty)

private theorem polyNonemptyPathCheck : IsPolyTime nonemptyPathCheck :=
  IsPolyTime.combine Bool.and polySpellingCheck polyContinuityCheck

private theorem polyPathCheck : IsPolyTime pathCheck :=
  IsPolyTime.combine Bool.or polyEmptyPathCheck polyNonemptyPathCheck

private theorem polyVerifyRaw : IsPolyTime verifyRaw :=
  IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and
        (IsPolyTime.combine Bool.and
          (IsPolyTime.combine Bool.and
            (IsPolyTime.combine Bool.and
              (IsPolyTime.combine Bool.and
                (IsPolyTime.combine Bool.and
                  (IsPolyTime.combine Bool.and
                    (IsPolyTime.combine Bool.and polySyntaxChecks polySizeShapeChecks)
                    polyEdgeBoundCsp)
                  polyEdgeRoundTripCheck)
                polyEdgeProjectionCheck)
              polyLabelCsp)
            (polyEndpointCsp false))
          (polyEndpointCsp true))
        polyJointIndexCheck)
      polyRelationChecks)
    polyPathCheck

private def binaryCompatibilityVerifier (q : Bits × Bits) : Bool :=
  verifyRaw (bitEncode q)

private theorem isPolyTime_binaryCompatibilityVerifier :
    IsPolyTime binaryCompatibilityVerifier := by
  obtain ⟨m⟩ := polyVerifyRaw
  obtain ⟨mach⟩ := tm2ComputableInPolyTime_comp (f := id)
    (g := verifyRaw) DenseSAT.EncodeBits.computable m
  refine ⟨{ mach with outputsFun := fun q => ?_ }⟩
  exact mach.outputsFun (bitEncode q)

private abbrev VerifierCertificate :=
  Bits × (Bits × (Bits × (Bits × (Bits × (Bits × (Bits × Bits))))))

private theorem fieldFirstAny {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : field true false (bitEncode (a, b)) = bitEncode a := by
  change field true false (delimit (bitEncode a) ++ bitEncode b) = bitEncode a
  simp [field_delimit]

private theorem fieldRestAny {α β : Type*} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : field false true (bitEncode (a, b)) = bitEncode b := by
  change field false true (delimit (bitEncode a) ++ bitEncode b) = bitEncode b
  simp [field_delimit]

private theorem fieldFirstBits {α : Type*} [BitstringEncoding α] (a : Bits) (b : α) :
    unframeBits (field true false (bitEncode (a, b))) = a := by
  change unframeBits (field true false (delimit (bitEncode a) ++ bitEncode b)) = a
  simp [field_delimit, unframeBits_encode]

private theorem fieldRestBits {α : Type*} [BitstringEncoding α] (a : Bits) (b : α) :
    field false true (bitEncode (a, b)) = bitEncode b := by
  change field false true (delimit (bitEncode a) ++ bitEncode b) = bitEncode b
  simp [field_delimit]

private theorem inputRaw_pair (x w : Bits) : inputRaw (bitEncode (x, w)) = x := by
  change unframeBits (field true false (delimit (bitEncode x) ++ bitEncode w)) = x
  simp [field_delimit, unframeBits_encode]

private theorem witnessRaw_pair (x w : Bits) : witnessRaw (bitEncode (x, w)) = w := by
  change unframeBits (field false true (delimit (bitEncode x) ++ bitEncode w)) = w
  simp [field_delimit, unframeBits_encode]

private theorem inputFields_encode
    (i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool)
    (w : Bits) :
    let s := bitEncode (bitEncode i, w)
    inputNat s = bitEncode i.1 ∧ inputEdges s = bitEncode i.2.1 ∧
      inputLabels s = bitEncode i.2.2.1 ∧ inputQueryEnc s = bitEncode i.2.2.2 ∧
      inputQuery s = i.2.2.2 := by
  dsimp
  simp only [inputNat, inputRest₁, inputEdges, inputRest₂, inputLabels,
    inputQueryEnc, inputQuery, inputRaw_pair]
  change field true false (bitEncode i) = bitEncode i.1 ∧
    field true false (field false true (bitEncode i)) = bitEncode i.2.1 ∧
    field true false (field false true (field false true (bitEncode i))) =
      bitEncode i.2.2.1 ∧
    field false true (field false true (field false true (bitEncode i))) =
      bitEncode i.2.2.2 ∧ _
  rcases i with ⟨n, edges, labels, query⟩
  simp only [fieldFirstAny, fieldRestAny,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, unframeBits_encode]
  simp

private theorem witnessFields_encode (x : Bits) (c : VerifierCertificate) :
    let s := bitEncode (x, bitEncode c)
    witOrig s = c.1 ∧ witTau s = c.2.1 ∧ witEdgeBounds s = c.2.2.1 ∧
      witVertices s = c.2.2.2.1 ∧ witJointU s = c.2.2.2.2.1 ∧
      witJointV s = c.2.2.2.2.2.1 ∧ witLast s = c.2.2.2.2.2.2.1 ∧
      witFirst s = c.2.2.2.2.2.2.2 := by
  rcases c with ⟨a, b, c, d, e, f, g, h⟩
  dsimp
  simp only [witOrig, witTau, witEdgeBounds, witVertices, witJointU, witJointV,
    witLast, witFirst, witRest₁, witRest₂, witRest₃, witRest₄, witRest₅,
    witRest₆, witRest₇, witnessRaw_pair]
  simp only [fieldFirstBits, fieldRestBits, unframeBits_encode]
  simp

private def rawFrames (xs : List Bits) : Bits := (xs.map delimit).flatten

private def labelCode (x : Bits) : ℕ := Computability.decodeNat (x ++ [true])

private def edgeBoundConstraints (es : List (ℕ × ℕ)) : List Constraint :=
  es.map fun e => (e.1, e.2, [(0, 0)])

private def vertexConstraints {n : ℕ} (tau : Fin n → Bits) (q : List (Fin n)) :
    List Constraint :=
  q.map fun v => (v.val, v.val, [(labelCode (tau v), labelCode (tau v))])

private def adjacentPairs {α : Type*} : List α → List (α × α)
  | a :: b :: xs => (a, b) :: adjacentPairs (b :: xs)
  | _ => []

private def jointConstraints {n : ℕ} (right : Bool) (es : List (ℕ × ℕ))
    (q : List (Fin n)) : List Constraint :=
  (adjacentPairs q).map fun p =>
    let k := es.idxOf (p.1.val, p.2.val)
    let v := if right then p.2.val else p.1.val
    (k, k, [(v, v)])

private def lastVertex {n : ℕ} (q : List (Fin n)) : Bits :=
  Computability.encodeNat ((q.getLast?.map Fin.val).getD 0)

private def firstVertex {n : ℕ} (q : List (Fin n)) : Bits :=
  Computability.encodeNat ((q.head?.map Fin.val).getD 0)

private def canonicalCertificate {n : ℕ} (labels : List Bits) (tau : Fin n → Bits)
    (es : List (ℕ × ℕ)) (q : List (Fin n)) : VerifierCertificate :=
  (rawFrames labels,
    rawFrames (List.ofFn tau),
    bitEncode (edgeBoundConstraints es),
    bitEncode (vertexConstraints tau q),
    bitEncode (jointConstraints false es q),
    bitEncode (jointConstraints true es q),
    lastVertex q,
    firstVertex q)

private theorem labelCode_encode (x : Bits) :
    Computability.encodeNat (labelCode x) = x ++ [true] := by
  exact (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).2
    (Or.inr (by simp))

private theorem labelTable_rawFrames (xs : List Bits) :
    labelTable (rawFrames xs) = bitEncode (xs.map labelCode) := by
  rw [rawFrames, labelTable_frames]
  change rawFrames (xs.map fun p => p ++ [true]) =
    rawFrames ((xs.map labelCode).map Computability.encodeNat)
  rw [List.map_map]
  apply congrArg rawFrames
  apply List.map_congr_left
  intro x hx
  exact (labelCode_encode x).symm

private theorem bitEncode_list_frames {α : Type*} [BitstringEncoding α] (xs : List α) :
    bitEncode xs = rawFrames (xs.map bitEncode) := by
  rw [show bitEncode xs = (List.map delimit (List.map bitEncode xs)).flatten by rfl]
  rfl

private theorem bitEncode_singleton_nat (x : ℕ) :
    bitEncode [x] = delimit (Computability.encodeNat x) := by
  rw [bitEncode_list_frames]
  simp [rawFrames, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]

private theorem singletonDomains_encode (xs : List ℕ) :
    singletonDomains (bitEncode xs) = bitEncode (xs.map fun x => [x]) := by
  rw [bitEncode_list_frames]
  change singletonDomains (rawFrames (xs.map Computability.encodeNat)) = _
  rw [rawFrames, singletonDomains_frames, bitEncode_list_frames]
  unfold rawFrames
  simp only [List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  change delimit (delimit (Computability.encodeNat x)) = delimit (bitEncode [x])
  rw [bitEncode_singleton_nat]

private theorem cspCheck_singletons (a : List ℕ) (cs : List Constraint)
    (hwell : ∀ c ∈ cs, c.1 < a.length ∧ c.2.1 < a.length)
    (hrel : ∀ c ∈ cs, (a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2) :
    CspVerify.cspCheck (bitEncode (a.map fun x => [x], cs)) (bitEncode a) = true := by
  rw [CspVerify.cspCheck_iff]
  refine ⟨(a.map fun x => [x], cs), a, bitDecode_bitEncode _, bitDecode_bitEncode _,
    ?_, ?_, ?_, hrel⟩
  · simpa [MetaMathlibExt.Complexity.NPComplete.BinaryCsp.WellFormed] using hwell
  · simp
  · intro d hd
    rw [List.getD_eq_getElem _ _ hd, List.getD_eq_getElem _ _ (by simpa using hd),
      List.getElem_map]
    simp

private theorem rawFrames_decode (xs : List Bits) :
    undelimitBlocks (rawFrames xs) = some xs := by
  exact undelimitBlocks_flatten_delimit xs

private theorem canonical_syntaxChecks {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n)) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    syntaxChecks (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  let s := bitEncode (bitEncode i, bitEncode c)
  have hi := inputFields_encode i (bitEncode c)
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hi hw
  rcases hi with ⟨hn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [syntaxChecks, Bool.and_eq_true, rawEq_iff]
  have h1 : inputRaw (bitEncode (bitEncode (n, es, labels, query),
      bitEncode (canonicalCertificate labels tau es q))) =
      rebuildInput (bitEncode (bitEncode (n, es, labels, query),
        bitEncode (canonicalCertificate labels tau es q))) := by
    rw [inputRaw_pair]
    simp only [rebuildInput, hn, he, hl, hqe]
    rfl
  have h2 : witnessRaw (bitEncode (bitEncode (n, es, labels, query),
      bitEncode (canonicalCertificate labels tau es q))) =
      rebuildWitness (bitEncode (bitEncode (n, es, labels, query),
        bitEncode (canonicalCertificate labels tau es q))) := by
    rw [witnessRaw_pair]
    simp only [rebuildWitness, ho, ht, heb, hv, hju, hjv, hz, hy,
      encodeRawBits_eq]
    rfl
  have h3 : inputLabels (bitEncode (bitEncode (n, es, labels, query),
      bitEncode (canonicalCertificate labels tau es q))) =
      encodeRawLabels (witOrig (bitEncode (bitEncode (n, es, labels, query),
        bitEncode (canonicalCertificate labels tau es q)))) := by
    rw [hl, ho]
    change bitEncode labels = encodeRawLabels (rawFrames labels)
    exact (encodeRawLabels_frames labels).symm
  have h4 : inputQueryEnc (bitEncode (bitEncode (n, es, labels, query),
      bitEncode (canonicalCertificate labels tau es q))) =
      encodeRawBits (inputQuery (bitEncode (bitEncode (n, es, labels, query),
        bitEncode (canonicalCertificate labels tau es q)))) := by
    rw [hqe, hq, encodeRawBits_eq]
  have h5 : (undelimitBlocks (witOrig (bitEncode (bitEncode (n, es, labels, query),
      bitEncode (canonicalCertificate labels tau es q))))).isSome = true := by
    rw [ho]
    change (undelimitBlocks (rawFrames labels)).isSome = true
    rw [rawFrames_decode]
    simp
  have h6 : (undelimitBlocks (witTau (bitEncode (bitEncode (n, es, labels, query),
      bitEncode (canonicalCertificate labels tau es q))))).isSome = true := by
    rw [ht]
    change (undelimitBlocks (rawFrames (List.ofFn tau))).isSome = true
    rw [rawFrames_decode]
    simp
  have h7 : edgeSyntax (inputEdges (bitEncode (bitEncode (n, es, labels, query),
      bitEncode (canonicalCertificate labels tau es q)))) = true := by
    rw [he, edgeSyntax_encode]
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

private theorem canonical_sizeShapeChecks {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n))
    (hlen : labels.length = n)
    (hshape : ∀ v : Fin n, labels[v.val].length = (tau v).length) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    sizeShapeChecks (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hi := inputFields_encode i (bitEncode c)
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hi hw
  rcases hi with ⟨hn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [sizeShapeChecks, Bool.and_eq_true, rawEq_iff]
  constructor
  · rw [hn, ho]
    change countGuard (bitEncode n, (labels.map delimit).flatten) = true
    rw [countGuard_spec]
    simp only [MetaMathlibExt.BinaryNatEncoding.bitEncode_nat,
      Computability.decode_encodeNat]
    exact hlen
  · rw [ho, ht]
    change rawLabelShape (rawFrames labels) = rawLabelShape (rawFrames (List.ofFn tau))
    rw [rawFrames, rawFrames, rawLabelShape_frames, rawLabelShape_frames]
    apply congrArg (fun xs : List Bits => (xs.map delimit).flatten)
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk hk'
      simp only [List.getElem_map, List.getElem_ofFn]
      have hs := hshape ⟨k, by simpa [hlen] using hk⟩
      rw [hs]

private theorem zeroDomains_rawFrames (xs : List Bits) :
    marks (delimit [false]) (rawFrames xs) =
      bitEncode (List.replicate xs.length [0]) := by
  rw [rawFrames, marks_frames, bitEncode_list_frames]
  unfold rawFrames
  simp [List.map_replicate, bitEncode_singleton_nat,
    MetaMathlibExt.TM2Recursive.encodeNat_zero, delimit]

private theorem zeroAssignment_rawFrames (xs : List Bits) :
    marks [false] (rawFrames xs) = bitEncode (List.replicate xs.length 0) := by
  rw [rawFrames, marks_frames, bitEncode_list_frames]
  unfold rawFrames
  simp [List.map_replicate,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat,
    MetaMathlibExt.TM2Recursive.encodeNat_zero, delimit]

private theorem cspInstance_encode (ds : List (List ℕ)) (cs : List Constraint) :
    cspInstance (bitEncode ds) (bitEncode cs) = bitEncode (ds, cs) := rfl

private theorem canonical_edgeBoundCsp {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n))
    (hbound : ∀ e ∈ es, e.1 < labels.length ∧ e.2 < labels.length) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    edgeBoundCsp (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hw
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [edgeBoundCsp, zeroDomains, zeroAssignment, ho, heb]
  change CspVerify.cspCheck
    (cspInstance (marks (delimit [false]) (rawFrames labels))
      (bitEncode (edgeBoundConstraints es)))
    (marks [false] (rawFrames labels)) = true
  rw [zeroDomains_rawFrames, zeroAssignment_rawFrames, cspInstance_encode]
  have hw : ∀ c ∈ edgeBoundConstraints es,
      c.1 < (List.replicate labels.length 0).length ∧
        c.2.1 < (List.replicate labels.length 0).length := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    simpa [edgeBoundConstraints] using hbound e he
  have hr : ∀ c ∈ edgeBoundConstraints es,
      ((List.replicate labels.length 0).getD c.1 0,
        (List.replicate labels.length 0).getD c.2.1 0) ∈ c.2.2 := by
    intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    have hb := hbound e he
    simp [hb.1, hb.2]
  simpa only [List.map_replicate] using
    cspCheck_singletons (List.replicate labels.length 0) (edgeBoundConstraints es) hw hr

private theorem edgeBoundPairs (es : List (ℕ × ℕ)) :
    (edgeBoundConstraints es).map (fun c => (c.1, c.2.1)) = es := by
  rw [edgeBoundConstraints, List.map_map]
  induction es with
  | nil => rfl
  | cons e es ih =>
      simp only [List.map_cons]
      rw [ih]
      rcases e
      rfl

private theorem canonical_edgeRoundTripCheck {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n)) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    edgeRoundTripCheck (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hi := inputFields_encode i (bitEncode c)
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hi hw
  rcases hi with ⟨hn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [edgeRoundTripCheck, rawEq_iff, he, heb]
  change bitEncode es = constraintEdges (bitEncode (edgeBoundConstraints es))
  rw [constraintEdges_encode]
  exact congrArg bitEncode (edgeBoundPairs es).symm

private theorem canonical_edgeProjectionCheck {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n)) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    edgeProjectionCheck (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hi := inputFields_encode i (bitEncode c)
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hi hw
  rcases hi with ⟨hn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [edgeProjectionCheck, Bool.and_eq_true, rawEq_iff, heb, he]
  constructor
  · change recordField 0 (bitEncode (edgeBoundConstraints es)) =
      edgeProjection false (bitEncode es)
    rw [recordField_encode, edgeProjection_encode]
    rw [edgeBoundConstraints, List.map_map]
    apply congrArg bitEncode
    simp
  · change recordField 1 (bitEncode (edgeBoundConstraints es)) =
      edgeProjection true (bitEncode es)
    rw [recordField_encode, edgeProjection_encode]
    rw [edgeBoundConstraints, List.map_map]
    apply congrArg bitEncode
    simp

private theorem canonical_jointIndexCheck {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n)) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    jointIndexCheck (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hw
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [jointIndexCheck, rawEq_iff, hju, hjv]
  change recordField 0 (bitEncode (jointConstraints false es q)) =
    recordField 0 (bitEncode (jointConstraints true es q))
  rw [recordField_encode, recordField_encode]
  simp only [jointConstraints, List.map_map]
  apply congrArg bitEncode
  apply List.map_congr_left
  intro p hp
  simp

private theorem relationCount_of_singletons (cs : List Constraint)
    (h : ∀ c ∈ cs, c.2.2.length = 1) :
    cs.length = (cs.flatMap fun c => c.2.2).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      rw [h c (by simp), ih (fun d hd => h d (by simp [hd]))]
      omega

private theorem canonical_relationChecks {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n)) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    relationChecks (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hw
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [relationChecks, Bool.and_eq_true, hv, hju, hjv]
  change (relationCountCheck (bitEncode (vertexConstraints tau q)) = true ∧
      relationCountCheck (bitEncode (jointConstraints false es q)) = true) ∧
    relationCountCheck (bitEncode (jointConstraints true es q)) = true
  rw [relationCountCheck_encode, relationCountCheck_encode, relationCountCheck_encode]
  refine ⟨⟨relationCount_of_singletons _ ?_, relationCount_of_singletons _ ?_⟩,
    relationCount_of_singletons _ ?_⟩
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    rfl
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    rfl
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    rfl

private theorem canonical_labelCsp {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n)) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    labelCsp (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hw
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [labelCsp, labelDomains, labelAssignment, ht, hv]
  change CspVerify.cspCheck
    (cspInstance (singletonDomains (labelTable (rawFrames (List.ofFn tau))))
      (bitEncode (vertexConstraints tau q)))
    (labelTable (rawFrames (List.ofFn tau))) = true
  rw [labelTable_rawFrames, singletonDomains_encode, cspInstance_encode]
  let a := (List.ofFn tau).map labelCode
  apply cspCheck_singletons
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    simp
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    have hget : a.getD v.val 0 = labelCode (tau v) := by
      rw [List.getD_eq_getElem _ _ (by simp [a]), List.getElem_map, List.getElem_ofFn]
    simp

private theorem map_getD_idxOf {α β : Type*} [BEq α] [LawfulBEq α]
    (l : List α) (x : α) (hx : x ∈ l) (f : α → β) (d : β) :
    (l.map f).getD (l.idxOf x) d = f x := by
  have hi := List.idxOf_lt_length_of_mem hx
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getElem_idxOf hi]

private theorem adjacentPairs_mem {n : ℕ} {es : List (ℕ × ℕ)} :
    ∀ {q : List (Fin n)}, q.IsChain (fun a b => (a.val, b.val) ∈ es) →
      ∀ p ∈ adjacentPairs q, (p.1.val, p.2.val) ∈ es := by
  intro q hq
  induction q with
  | nil => simp [adjacentPairs]
  | cons v q ih =>
      cases q with
      | nil => simp [adjacentPairs]
      | cons w qs =>
          intro p hp
          simp only [adjacentPairs, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hq.rel
          · exact ih hq.tail p hp

private theorem canonical_endpointCsp {n : ℕ} (right : Bool) (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n))
    (hchain : q.IsChain (fun a b => (a.val, b.val) ∈ es)) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    endpointCsp right (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hi := inputFields_encode i (bitEncode c)
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hi hw
  rcases hi with ⟨hn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  cases right with
  | false =>
      simp only [endpointCsp, endpointDomains, endpointAssignment, he, hju,
        Bool.false_eq_true, ↓reduceIte]
      change CspVerify.cspCheck
        (cspInstance (singletonDomains (edgeProjection false (bitEncode es)))
          (bitEncode (jointConstraints false es q)))
        (edgeProjection false (bitEncode es)) = true
      rw [edgeProjection_encode, singletonDomains_encode, cspInstance_encode]
      apply cspCheck_singletons
      · intro c hc
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        have hm := adjacentPairs_mem hchain p hp
        have hi := List.idxOf_lt_length_of_mem hm
        simpa [jointConstraints] using And.intro hi hi
      · intro c hc
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        have hm := adjacentPairs_mem hchain p hp
        have hg := map_getD_idxOf es (p.1.val, p.2.val) hm (fun e => e.1) 0
        simpa using hg
  | true =>
      simp only [endpointCsp, endpointDomains, endpointAssignment, he, hjv,
        ↓reduceIte]
      change CspVerify.cspCheck
        (cspInstance (singletonDomains (edgeProjection true (bitEncode es)))
          (bitEncode (jointConstraints true es q)))
        (edgeProjection true (bitEncode es)) = true
      rw [edgeProjection_encode, singletonDomains_encode, cspInstance_encode]
      apply cspCheck_singletons
      · intro c hc
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        have hm := adjacentPairs_mem hchain p hp
        have hi := List.idxOf_lt_length_of_mem hm
        simpa [jointConstraints] using And.intro hi hi
      · intro c hc
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        have hm := adjacentPairs_mem hchain p hp
        have hg := map_getD_idxOf es (p.1.val, p.2.val) hm (fun e => e.2) 0
        simpa using hg

private theorem flatMap_singleton_eq_map {α β : Type*} (f : α → β) :
    ∀ xs : List α, xs.flatMap (fun x => [f x]) = xs.map f
  | [] => rfl
  | x :: xs => by simp [flatMap_singleton_eq_map f xs]

private theorem vertexRelations {n : ℕ} (tau : Fin n → Bits) (q : List (Fin n)) :
    ((vertexConstraints tau q).flatMap fun c => c.2.2) =
      q.map fun v => (labelCode (tau v), labelCode (tau v)) := by
  rw [vertexConstraints, List.flatMap_map]
  exact flatMap_singleton_eq_map _ q

private theorem jointRelations {n : ℕ} (right : Bool) (es : List (ℕ × ℕ))
    (q : List (Fin n)) :
    ((jointConstraints right es q).flatMap fun c => c.2.2) =
      (adjacentPairs q).map fun p =>
        let v := if right then p.2.val else p.1.val
        (v, v) := by
  rw [jointConstraints, List.flatMap_map]
  exact flatMap_singleton_eq_map _ (adjacentPairs q)

private theorem vertexCodes_encode {n : ℕ} (tau : Fin n → Bits) (q : List (Fin n)) :
    edgeProjection false (recordRelations (bitEncode (vertexConstraints tau q))) =
      bitEncode (q.map fun v => labelCode (tau v)) := by
  rw [recordRelations_encode, vertexRelations, edgeProjection_encode]
  apply congrArg bitEncode
  simp [List.map_map]

private theorem jointValues_encode {n : ℕ} (right : Bool) (es : List (ℕ × ℕ))
    (q : List (Fin n)) :
    edgeProjection false (recordRelations (bitEncode (jointConstraints right es q))) =
      bitEncode ((adjacentPairs q).map fun p => if right then p.2.val else p.1.val) := by
  rw [recordRelations_encode, jointRelations, edgeProjection_encode]
  apply congrArg bitEncode
  simp [List.map_map]

private theorem recordVertices_encode {n : ℕ} (tau : Fin n → Bits) (q : List (Fin n)) :
    recordField 0 (bitEncode (vertexConstraints tau q)) = bitEncode (q.map Fin.val) := by
  rw [recordField_encode]
  apply congrArg bitEncode
  simp [vertexConstraints, List.map_map]

private theorem labelCodes_canonical (xs : List Bits) :
    validCodes (bitEncode (xs.map labelCode)) = true := by
  rw [bitEncode_list_frames, rawFrames, validCodes_frames]
  intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
  rw [MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, labelCode_encode]
  simp

private theorem dropLabelCodes (xs : List Bits) :
    dropCodeLast (bitEncode (xs.map labelCode)) = xs.flatten := by
  rw [bitEncode_list_frames, rawFrames, dropCode_frames]
  apply congrArg List.flatten
  rw [List.map_map, List.map_map]
  have h : xs.map ((List.dropLast ∘ bitEncode) ∘ labelCode) = xs.map id := by
    apply List.map_congr_left
    intro x hx
    simp only [Function.comp_apply, MetaMathlibExt.BinaryNatEncoding.bitEncode_nat]
    rw [labelCode_encode]
    simp
  simpa only [List.map_id] using h

private theorem canonical_spellingCheck {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n))
    (hspell : (q.map tau).flatten = query) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    spellingCheck (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hi := inputFields_encode i (bitEncode c)
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hi hw
  rcases hi with ⟨hn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [spellingCheck, vertexCodes, hv, hq, Bool.and_eq_true, rawEq_iff]
  change validCodes
      (edgeProjection false (recordRelations (bitEncode (vertexConstraints tau q)))) = true ∧
    dropCodeLast
      (edgeProjection false (recordRelations (bitEncode (vertexConstraints tau q)))) = query
  rw [vertexCodes_encode]
  constructor
  · have hc := labelCodes_canonical (q.map tau)
    rw [List.map_map] at hc
    have hm : q.map (labelCode ∘ tau) = q.map (fun v => labelCode (tau v)) := by
      apply List.map_congr_left
      intro v hv
      rfl
    rw [hm] at hc
    exact hc
  · have hd := dropLabelCodes (q.map tau)
    rw [List.map_map, hspell] at hd
    have hm : q.map (labelCode ∘ tau) = q.map (fun v => labelCode (tau v)) := by
      apply List.map_congr_left
      intro v hv
      rfl
    rw [hm] at hd
    exact hd

private theorem adjacentPairs_left {α : Type*} (a : α) : ∀ xs : List α,
    (adjacentPairs (a :: xs)).map Prod.fst ++
      [(a :: xs).getLast (by simp)] = a :: xs
  | [] => rfl
  | b :: xs => by
      change a :: ((adjacentPairs (b :: xs)).map Prod.fst ++
        [(b :: xs).getLast (by simp)]) = a :: b :: xs
      rw [adjacentPairs_left b xs]

private theorem adjacentPairs_right {α : Type*} (a : α) : ∀ xs : List α,
    [a] ++ (adjacentPairs (a :: xs)).map Prod.snd = a :: xs
  | [] => rfl
  | b :: xs => by
      change a :: b :: (adjacentPairs (b :: xs)).map Prod.snd = a :: b :: xs
      rw [show b :: (adjacentPairs (b :: xs)).map Prod.snd = b :: xs by
        simpa using adjacentPairs_right b xs]

private theorem canonical_continuityCheck {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n))
    (hqne : q ≠ []) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    continuityCheck (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hw
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  simp only [continuityCheck, jointValues, hv, hju, hjv, hz, hy,
    Bool.and_eq_true, rawEq_iff]
  change
    (edgeProjection false (recordRelations (bitEncode (jointConstraints false es q))) ++
      delimit (lastVertex q) = recordField 0 (bitEncode (vertexConstraints tau q))) ∧
    (delimit (firstVertex q) ++
      edgeProjection false (recordRelations (bitEncode (jointConstraints true es q))) =
        recordField 0 (bitEncode (vertexConstraints tau q)))
  rw [jointValues_encode, jointValues_encode, recordVertices_encode]
  cases q with
  | nil => exact (hqne rfl).elim
  | cons a xs =>
      have hlast : lastVertex (a :: xs) =
          Computability.encodeNat ((a :: xs).getLast (by simp)).val := by
        unfold lastVertex
        rw [List.getLast?_eq_some_getLast (by simp)]
        rfl
      have hfirst : firstVertex (a :: xs) = Computability.encodeNat a.val := by
        simp [firstVertex]
      rw [hlast, hfirst]
      constructor
      · change bitEncode ((adjacentPairs (a :: xs)).map fun p => p.1.val) ++
          delimit (Computability.encodeNat ((a :: xs).getLast (by simp)).val) =
            bitEncode ((a :: xs).map Fin.val)
        rw [← bitEncode_singleton_nat, ← bitEncode_list_append]
        apply congrArg bitEncode
        have hh := congrArg (List.map Fin.val) (adjacentPairs_left a xs)
        simp only [List.map_append, List.map_map, List.map_singleton] at hh
        change ((adjacentPairs (a :: xs)).map fun p => p.1.val) ++
          [((a :: xs).getLast (by simp)).val] = (a :: xs).map Fin.val at hh
        exact hh
      · change delimit (Computability.encodeNat a.val) ++
          bitEncode ((adjacentPairs (a :: xs)).map fun p => p.2.val) =
            bitEncode ((a :: xs).map Fin.val)
        rw [← bitEncode_singleton_nat, ← bitEncode_list_append]
        apply congrArg bitEncode
        have hh := congrArg (List.map Fin.val) (adjacentPairs_right a xs)
        simp only [List.map_append, List.map_map, List.map_singleton] at hh
        change [a.val] ++ ((adjacentPairs (a :: xs)).map fun p => p.2.val) =
          (a :: xs).map Fin.val at hh
        exact hh

private theorem canonical_pathCheck {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n))
    (hspell : (q.map tau).flatten = query) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    pathCheck (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
    (n, es, labels, query)
  let c := canonicalCertificate labels tau es q
  have hi := inputFields_encode i (bitEncode c)
  have hw := witnessFields_encode (bitEncode i) c
  dsimp only [i, c] at hi hw
  rcases hi with ⟨hn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  cases q with
  | nil =>
      have hquery : query = [] := by simpa using hspell.symm
      subst query
      simp only [pathCheck, emptyPathCheck]
      rw [hv, hju, hjv, hq]
      simp [canonicalCertificate, vertexConstraints, jointConstraints, adjacentPairs]
      apply Or.inl
      rw [bitEncode_list_frames]
      rfl
  | cons a xs =>
      have hs := canonical_spellingCheck es labels query tau (a :: xs) hspell
      have hc := canonical_continuityCheck es labels query tau (a :: xs) (by simp)
      dsimp only at hs hc
      simp [pathCheck, nonemptyPathCheck, hs, hc]

private theorem canonical_verifyRaw {n : ℕ} (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (q : List (Fin n))
    (hlen : labels.length = n)
    (hbound : ∀ e ∈ es, e.1 < labels.length ∧ e.2 < labels.length)
    (hshape : ∀ v : Fin n, labels[v.val].length = (tau v).length)
    (hchain : q.IsChain (fun a b => (a.val, b.val) ∈ es))
    (hspell : (q.map tau).flatten = query) :
    let i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool :=
      (n, es, labels, query)
    let c := canonicalCertificate labels tau es q
    verifyRaw (bitEncode (bitEncode i, bitEncode c)) = true := by
  dsimp only
  have hsy := canonical_syntaxChecks es labels query tau q
  have hsz := canonical_sizeShapeChecks es labels query tau q hlen hshape
  have heb := canonical_edgeBoundCsp es labels query tau q hbound
  have hert := canonical_edgeRoundTripCheck es labels query tau q
  have hep := canonical_edgeProjectionCheck es labels query tau q
  have hl := canonical_labelCsp es labels query tau q
  have he0 := canonical_endpointCsp false es labels query tau q hchain
  have he1 := canonical_endpointCsp true es labels query tau q hchain
  have hj := canonical_jointIndexCheck es labels query tau q
  have hr := canonical_relationChecks es labels query tau q
  have hp := canonical_pathCheck es labels query tau q hspell
  dsimp only at hsy hsz heb hert hep hl he0 he1 hj hr hp
  simp [verifyRaw, hsy, hsz, heb, hert, hep, hl, he0, he1, hj, hr, hp]

private theorem exists_verifier_of_compatible
    (i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool)
    (hi : Domains.Biology.ComputationalBiology.StringToGraphMatching.IsCompatibleInstance i) :
    ∃ w, binaryCompatibilityVerifier (bitEncode i, w) = true := by
  open Domains.Biology.ComputationalBiology.StringToGraphMatching in
    rcases hi with ⟨⟨hlen, hbound⟩, p, hp, tau, htau, hspell⟩
  let c := canonicalCertificate i.2.2.1 tau i.2.1 p
  refine ⟨bitEncode c, ?_⟩
  change verifyRaw (bitEncode (bitEncode i, bitEncode c)) = true
  rcases i with ⟨n, es, labels, query⟩
  apply canonical_verifyRaw es labels query tau p hlen
  · intro e he
    have hb := hbound e he
    simpa [hlen] using hb
  · intro v
    have hv : labels[v.val] =
        Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceLabel
          (n, es, labels, query) v := by
      symm
      rw [Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceLabel,
        List.getD_eq_getElem _ _ (by simp [hlen])]
    rw [hv, ← htau v]
  · simpa [Domains.Biology.ComputationalBiology.StringToGraphMatching.IsPath,
      Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceGraph] using hp
  · exact hspell

private theorem undelimitBlocksAux_eq_some_raw :
    ∀ {fuel : ℕ} {x : Bits} {ps : List Bits},
      undelimitBlocksAux fuel x = some ps → x = rawFrames ps := by
  intro fuel
  induction fuel with
  | zero =>
      intro x ps h
      cases x with
      | nil =>
          simp [undelimitBlocksAux] at h
          subst ps
          rfl
      | cons b x => simp [undelimitBlocksAux] at h
  | succ fuel ih =>
      intro x ps h
      cases x with
      | nil =>
          simp [undelimitBlocksAux] at h
          subst ps
          rfl
      | cons b x =>
          simp only [undelimitBlocksAux] at h
          cases hu : undelimit (b :: x) with
          | none => simp [hu] at h
          | some pr =>
              rcases pr with ⟨p, r⟩
              simp only [hu, Option.bind_some] at h
              cases hr : undelimitBlocksAux fuel r with
              | none => simp [hr] at h
              | some qs =>
                  simp only [hr, Option.map_some, Option.some.injEq] at h
                  subst ps
                  have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
                  rw [hx, ih hr]
                  rfl

private theorem undelimitBlocks_eq_some_raw {x : Bits} {ps : List Bits}
    (h : undelimitBlocks x = some ps) : x = rawFrames ps := by
  exact undelimitBlocksAux_eq_some_raw h

private theorem optionMapM_eq_some_forall₂ {α β : Type*} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys ↔
      List.Forall₂ (fun x y => f x = some y) xs ys
  | [], [] => by simp
  | [], _ :: _ => by simp
  | x :: xs, [] => by
      constructor
      · intro h
        simp only [List.mapM_cons] at h
        cases hx : f x with
        | none => simp [hx] at h
        | some y =>
            cases ht : xs.mapM f <;> simp [hx, ht] at h
      · intro h
        cases h
  | x :: xs, y :: ys => by
      constructor
      · intro h
        simp only [List.mapM_cons] at h
        cases hx : f x with
        | none => simp [hx] at h
        | some z =>
            cases ht : xs.mapM f with
            | none => simp [hx, ht] at h
            | some zs =>
                simp only [hx, ht] at h
                rcases h with ⟨rfl, rfl⟩
                exact List.Forall₂.cons hx ((optionMapM_eq_some_forall₂ f).mp ht)
      · intro h
        cases h with
        | cons hx ht =>
            have hs := (optionMapM_eq_some_forall₂ f).mpr ht
            simp [List.mapM_cons, hx, hs]

private theorem bitDecode_list_frames {α : Type*} [BitstringEncoding α]
    {x : Bits} {xs : List α} (h : bitDecode x = some xs) :
    ∃ ps : List Bits, x = rawFrames ps ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps xs := by
  change (undelimitBlocks x).bind (fun ps => ps.mapM bitDecode) = some xs at h
  cases hu : undelimitBlocks x with
  | none => simp [hu] at h
  | some ps =>
      simp only [hu, Option.bind_some] at h
      exact ⟨ps, undelimitBlocks_eq_some_raw hu,
        (optionMapM_eq_some_forall₂ bitDecode).mp h⟩

private theorem bitDecode_pair_frame {α β : Type*} [BitstringEncoding α]
    [BitstringEncoding β] {x : Bits} {a : α} {b : β} (h : bitDecode x = some (a, b)) :
    ∃ u v : Bits, x = delimit u ++ v ∧ bitDecode u = some a ∧ bitDecode v = some b := by
  change (match undelimit x with
    | none => none
    | some (u, v) =>
      match bitDecode (α := α) u, bitDecode (α := β) v with
      | some a, some b => some (a, b)
      | _, _ => none) = some (a, b) at h
  cases hu : undelimit x with
  | none => simp [hu] at h
  | some pr =>
      rcases pr with ⟨u, v⟩
      simp only [hu] at h
      cases ha : bitDecode (α := α) u <;>
        cases hb : bitDecode (α := β) v <;> simp_all
      rename_i a' b'
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨u, v, (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu, ha, hb⟩

private theorem bitDecode_rawFrames_of_forall₂ {α : Type*} [BitstringEncoding α]
    {ps : List Bits} {xs : List α}
    (h : List.Forall₂ (fun p a => bitDecode p = some a) ps xs) :
    bitDecode (rawFrames ps) = some xs := by
  change (undelimitBlocks (rawFrames ps)).bind (fun qs => qs.mapM bitDecode) = some xs
  rw [rawFrames_decode]
  exact (optionMapM_eq_some_forall₂ bitDecode).mpr h

private theorem edgeProjection_frames (second : Bool) {ps : List Bits}
    {es : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun p e => bitDecode p = some e) ps es) :
    ∃ qs : List Bits,
      edgeProjection second (rawFrames ps) = rawFrames qs ∧
      List.Forall₂ (fun p n => bitDecode p = some n) qs
        (es.map fun e => if second then e.2 else e.1) := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons hp hps ih =>
      rename_i p e ps es
      rcases bitDecode_pair_frame hp with ⟨u, v, rfl, hu, hv⟩
      rcases ih with ⟨qs, hproj, hdec⟩
      cases second
      · refine ⟨u :: qs, ?_, ?_⟩
        · change edgeProjection false
            (delimit (delimit u ++ v) ++ rawFrames ps) = rawFrames (u :: qs)
          rw [edgeProjectionFirst_frame, hproj]
          rfl
        · exact .cons hu hdec
      · refine ⟨v :: qs, ?_, ?_⟩
        · change edgeProjection true
            (delimit (delimit u ++ v) ++ rawFrames ps) = rawFrames (v :: qs)
          rw [edgeProjectionSecond_frame, hproj]
          rfl
        · exact .cons hv hdec

private theorem edgeProjection_decode (second : Bool) {x : Bits} {es : List (ℕ × ℕ)}
    (h : bitDecode x = some es) :
    bitDecode (edgeProjection second x) =
      some (es.map fun e => if second then e.2 else e.1) := by
  rcases bitDecode_list_frames h with ⟨ps, rfl, hps⟩
  rcases edgeProjection_frames second hps with ⟨qs, hq, hdec⟩
  rw [hq]
  exact bitDecode_rawFrames_of_forall₂ hdec

private theorem constraint_frame {x : Bits} {c : Constraint} (h : bitDecode x = some c) :
    ∃ u v r : Bits, x = delimit u ++ delimit v ++ r ∧
      bitDecode u = some c.1 ∧ bitDecode v = some c.2.1 ∧
        bitDecode r = some c.2.2 := by
  rcases c with ⟨a, b, rel⟩
  rcases bitDecode_pair_frame h with ⟨u, rest, hx, hu, hrest⟩
  rcases bitDecode_pair_frame hrest with ⟨v, r, hvr, hv, hr⟩
  exact ⟨u, v, r, by rw [hx, hvr, List.append_assoc], hu, hv, hr⟩

private theorem recordField_frames (target : Fin 2) {ps : List Bits} {cs : List Constraint}
    (h : List.Forall₂ (fun p c => bitDecode p = some c) ps cs) :
    ∃ qs : List Bits,
      recordField target (rawFrames ps) = rawFrames qs ∧
      List.Forall₂ (fun p n => bitDecode p = some n) qs
        (cs.map fun c => if target = 0 then c.1 else c.2.1) := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons hp hps ih =>
      rename_i p c ps cs
      rcases constraint_frame hp with ⟨u, v, r, rfl, hu, hv, hr⟩
      rcases ih with ⟨qs, hq, hdec⟩
      fin_cases target
      · refine ⟨u :: qs, ?_, .cons hu hdec⟩
        change recordField 0
          (delimit (delimit u ++ delimit v ++ r) ++ rawFrames ps) = rawFrames (u :: qs)
        rw [recordFieldFirst_frame]
        have hq0 : recordField 0 (rawFrames ps) = rawFrames qs := by simpa using hq
        rw [hq0]
        rfl
      · refine ⟨v :: qs, ?_, .cons hv hdec⟩
        change recordField 1
          (delimit (delimit u ++ delimit v ++ r) ++ rawFrames ps) = rawFrames (v :: qs)
        rw [recordFieldSecond_frame]
        have hq1 : recordField 1 (rawFrames ps) = rawFrames qs := by simpa using hq
        rw [hq1]
        rfl

private theorem recordField_decode (target : Fin 2) {x : Bits} {cs : List Constraint}
    (h : bitDecode x = some cs) :
    bitDecode (recordField target x) =
      some (cs.map fun c => if target = 0 then c.1 else c.2.1) := by
  rcases bitDecode_list_frames h with ⟨ps, rfl, hps⟩
  rcases recordField_frames target hps with ⟨qs, hq, hdec⟩
  rw [hq]
  exact bitDecode_rawFrames_of_forall₂ hdec

private theorem rawFrames_append (xs ys : List Bits) :
    rawFrames (xs ++ ys) = rawFrames xs ++ rawFrames ys := by
  simp [rawFrames, List.map_append, List.flatten_append]

private theorem forall₂_append {α β : Type*} {r : α → β → Prop}
    {xs ys : List α} {as bs : List β}
    (h₁ : List.Forall₂ r xs as) (h₂ : List.Forall₂ r ys bs) :
    List.Forall₂ r (xs ++ ys) (as ++ bs) := by
  induction h₁ with
  | nil => exact h₂
  | cons hxy hrest ih => exact .cons hxy ih

private theorem recordRelations_frames {ps : List Bits} {cs : List Constraint}
    (h : List.Forall₂ (fun p c => bitDecode p = some c) ps cs) :
    ∃ qs : List Bits,
      recordRelations (rawFrames ps) = rawFrames qs ∧
      List.Forall₂ (fun p e => bitDecode p = some e) qs
        (cs.flatMap fun c => c.2.2) := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons hp hps ih =>
      rename_i p c ps cs
      rcases constraint_frame hp with ⟨u, v, r, rfl, hu, hv, hr⟩
      rcases bitDecode_list_frames hr with ⟨rs, rfl, hrs⟩
      rcases ih with ⟨qs, hq, hqs⟩
      refine ⟨rs ++ qs, ?_, ?_⟩
      · change recordRelations
          (delimit (delimit u ++ delimit v ++ rawFrames rs) ++ rawFrames ps) =
            rawFrames (rs ++ qs)
        rw [recordRelations_frame, hq, rawFrames_append]
      · exact forall₂_append hrs hqs

private theorem recordRelations_decode {x : Bits} {cs : List Constraint}
    (h : bitDecode x = some cs) :
    bitDecode (recordRelations x) = some (cs.flatMap fun c => c.2.2) := by
  rcases bitDecode_list_frames h with ⟨ps, rfl, hps⟩
  rcases recordRelations_frames hps with ⟨qs, hq, hdec⟩
  rw [hq]
  exact bitDecode_rawFrames_of_forall₂ hdec

private theorem constraintEdges_frames {ps : List Bits} {cs : List Constraint}
    (h : List.Forall₂ (fun p c => bitDecode p = some c) ps cs) :
    ∃ qs : List Bits,
      constraintEdges (rawFrames ps) = rawFrames qs ∧
      List.Forall₂ (fun p e => bitDecode p = some e) qs
        (cs.map fun c => (c.1, c.2.1)) := by
  induction h with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons hp hps ih =>
      rename_i p c ps cs
      rcases constraint_frame hp with ⟨u, v, r, rfl, hu, hv, hr⟩
      rcases ih with ⟨qs, hq, hdec⟩
      refine ⟨(delimit u ++ v) :: qs, ?_, ?_⟩
      · change constraintEdges
          (delimit (delimit u ++ delimit v ++ r) ++ rawFrames ps) =
            rawFrames ((delimit u ++ v) :: qs)
        rw [constraintEdges_frame, hq]
        rfl
      · have hp' : bitDecode (delimit u ++ v) = some (c.1, c.2.1) := by
          change (match undelimit (delimit u ++ v) with
            | none => none
            | some (a, b) =>
              match bitDecode (α := ℕ) a, bitDecode (α := ℕ) b with
              | some a, some b => some (a, b)
              | _, _ => none) = some (c.1, c.2.1)
          simp only [undelimit_delimit]
          rw [hu, hv]
        exact @List.Forall₂.cons Bits (ℕ × ℕ)
          (fun p e => bitDecode p = some e) _ _ _ _ hp' hdec

private theorem constraintEdges_decode {x : Bits} {cs : List Constraint}
    (h : bitDecode x = some cs) :
    bitDecode (constraintEdges x) = some (cs.map fun c => (c.1, c.2.1)) := by
  rcases bitDecode_list_frames h with ⟨ps, rfl, hps⟩
  rcases constraintEdges_frames hps with ⟨qs, hq, hdec⟩
  rw [hq]
  exact bitDecode_rawFrames_of_forall₂ hdec

private theorem bitDecode_delimit_pair {α β : Type*} [BitstringEncoding α]
    [BitstringEncoding β] (x y : Bits) (a : α) (b : β) :
    bitDecode (delimit x ++ y) = some (a, b) ↔
      bitDecode x = some a ∧ bitDecode y = some b := by
  change (match undelimit (delimit x ++ y) with
    | none => none
    | some (u, v) =>
      match bitDecode (α := α) u, bitDecode (α := β) v with
      | some a, some b => some (a, b)
      | _, _ => none) = some (a, b) ↔ _
  rw [undelimit_delimit]
  cases hx : bitDecode (α := α) x <;> cases hy : bitDecode (α := β) y <;> simp_all

private theorem cspCheck_parts (domains constraints assignment : Bits)
    (h : CspVerify.cspCheck (cspInstance domains constraints) assignment = true) :
    ∃ (ds : List (List ℕ)) (cs : List Constraint) (a : List ℕ),
      bitDecode domains = some ds ∧ bitDecode constraints = some cs ∧
      bitDecode assignment = some a ∧
      MetaMathlibExt.Complexity.NPComplete.BinaryCsp.WellFormed (ds, cs) ∧
      a.length = ds.length ∧
      (∀ d < ds.length, a.getD d 0 ∈ ds.getD d []) ∧
      ∀ c ∈ cs, (a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2 := by
  rw [CspVerify.cspCheck_iff] at h
  rcases h with ⟨⟨ds, cs⟩, a, hi, ha, hwf, hlen, hdom, hrel⟩
  have hparts := (bitDecode_delimit_pair domains constraints ds cs).mp hi
  exact ⟨ds, cs, a, hparts.1, hparts.2, ha, hwf, hlen, hdom, hrel⟩

private theorem accepted_decodes_input (x w : Bits)
    (h : binaryCompatibilityVerifier (x, w) = true) :
    ∃ i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool,
      bitDecode x = some i ∧
        Domains.Biology.ComputationalBiology.StringToGraphMatching.WellFormedInstance i := by
  change verifyRaw (bitEncode (x, w)) = true at h
  simp only [verifyRaw, Bool.and_eq_true] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsyntax, hsize⟩, hedgeCsp⟩, hedgeRound⟩, hedgeProj⟩,
      hlabelCsp⟩, hend0⟩, hend1⟩, hjoint⟩, hrelations⟩, hpath⟩
  simp only [syntaxChecks, Bool.and_eq_true, rawEq_iff] at hsyntax
  rcases hsyntax with
    ⟨⟨⟨⟨⟨⟨hinput, hwitness⟩, hlabelsRaw⟩, hqueryRaw⟩, horigSome⟩,
      htauSome⟩, hedgeSyntax⟩
  cases horig : undelimitBlocks (witOrig (bitEncode (x, w))) with
  | none => simp [horig] at horigSome
  | some labels =>
      cases htau : undelimitBlocks (witTau (bitEncode (x, w))) with
      | none => simp [htau] at htauSome
      | some tau =>
          have horigRaw := undelimitBlocks_eq_some_raw horig
          have htauRaw := undelimitBlocks_eq_some_raw htau
          have hedgeParts := cspCheck_parts
            (zeroDomains (bitEncode (x, w))) (witEdgeBounds (bitEncode (x, w)))
            (zeroAssignment (bitEncode (x, w))) (by simpa [edgeBoundCsp] using hedgeCsp)
          rcases hedgeParts with
            ⟨dsE, csE, aE, hdsE, hcsE, haE, hwfE, hlenE, hdomE, hrelE⟩
          have hedgeEq : inputEdges (bitEncode (x, w)) =
              constraintEdges (witEdgeBounds (bitEncode (x, w))) := by
            simpa only [edgeRoundTripCheck, rawEq_iff] using hedgeRound
          have hdecodeEdges : bitDecode (inputEdges (bitEncode (x, w))) =
              some (csE.map fun c => (c.1, c.2.1)) := by
            rw [hedgeEq]
            exact constraintEdges_decode hcsE
          have hdecodeLabels : bitDecode (inputLabels (bitEncode (x, w))) = some labels := by
            rw [hlabelsRaw, horigRaw]
            change bitDecode (encodeRawLabels ((labels.map delimit).flatten)) = some labels
            rw [encodeRawLabels_frames, bitDecode_bitEncode]
          have hdecodeQuery : bitDecode (inputQueryEnc (bitEncode (x, w))) =
              some (inputQuery (bitEncode (x, w))) := by
            rw [hqueryRaw, encodeRawBits_eq, bitDecode_bitEncode]
          have hdecodeNat : bitDecode (inputNat (bitEncode (x, w))) =
              some (Computability.decodeNat (inputNat (bitEncode (x, w)))) := by
            rfl
          let n := Computability.decodeNat (inputNat (bitEncode (x, w)))
          let edges := csE.map fun c => (c.1, c.2.1)
          let query := inputQuery (bitEncode (x, w))
          have hsize' := hsize
          simp only [sizeShapeChecks, Bool.and_eq_true, rawEq_iff] at hsize'
          rcases hsize' with ⟨hcount, hshape⟩
          have hlenLabels : labels.length = n := by
            rw [horigRaw] at hcount
            change countGuard
              (inputNat (bitEncode (x, w)), (labels.map delimit).flatten) = true at hcount
            rw [countGuard_spec] at hcount
            exact hcount
          have hdsCanon : bitDecode (zeroDomains (bitEncode (x, w))) =
              some (List.replicate labels.length [0]) := by
            unfold zeroDomains
            rw [horigRaw]
            rw [zeroDomains_rawFrames, bitDecode_bitEncode]
          have hdsEq : dsE = List.replicate labels.length [0] := by
            exact Option.some.inj (hdsE.symm.trans hdsCanon)
          refine ⟨(n, edges, labels, query), ?_, ?_⟩
          · rw [inputRaw_pair] at hinput
            rw [hinput]
            unfold rebuildInput
            apply (bitDecode_delimit_pair _ _ n (edges, labels, query)).2
            refine ⟨hdecodeNat, ?_⟩
            apply (bitDecode_delimit_pair _ _ edges (labels, query)).2
            refine ⟨hdecodeEdges, ?_⟩
            exact (bitDecode_delimit_pair _ _ labels query).2 ⟨hdecodeLabels, hdecodeQuery⟩
          · constructor
            · exact hlenLabels
            · intro e he
              obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
              have hb := hwfE c hc
              rw [hdsEq] at hb
              simpa [hlenLabels] using hb

private theorem relationCountCheck_sound {x : Bits} {cs : List Constraint}
    (hdecode : bitDecode x = some cs) (hcheck : relationCountCheck x = true) :
    cs.length = (cs.flatMap fun c => c.2.2).length := by
  rcases bitDecode_list_frames hdecode with ⟨ps, rfl, hps⟩
  rcases recordRelations_frames hps with ⟨qs, hq, hqs⟩
  simp only [relationCountCheck, rawEq_iff] at hcheck
  change marks [true] (rawFrames ps) =
    marks [true] (recordRelations (rawFrames ps)) at hcheck
  rw [hq] at hcheck
  rw [rawFrames, marks_frames, rawFrames, marks_frames] at hcheck
  have hl := congrArg List.length hcheck
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    List.length_singleton, nsmul_eq_mul, mul_one] at hl
  rw [hps.length_eq, hqs.length_eq] at hl
  exact hl

private theorem flatMap_length_ge_of_nonempty {α β : Type*} (f : α → List β) :
    ∀ {xs : List α}, (∀ x ∈ xs, 0 < (f x).length) →
      xs.length ≤ (xs.flatMap f).length
  | [], _ => by simp
  | x :: xs, h => by
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have hx := h x (by simp)
      have ht := flatMap_length_ge_of_nonempty f (xs := xs)
        (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

private theorem relation_lengths_one (cs : List Constraint)
    (hcount : cs.length = (cs.flatMap fun c => c.2.2).length)
    (hne : ∀ c ∈ cs, 0 < c.2.2.length) :
    ∀ c ∈ cs, c.2.2.length = 1 := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
      have hcpos := hne c (by simp)
      have htaille := flatMap_length_ge_of_nonempty (fun c : Constraint => c.2.2)
        (xs := cs) (fun d hd => hne d (List.mem_cons_of_mem c hd))
      simp only [List.length_cons, List.flatMap_cons, List.length_append] at hcount
      have hc : c.2.2.length = 1 := by omega
      have ht : cs.length = (cs.flatMap fun c => c.2.2).length := by omega
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact ih ht (fun e he => hne e (by simp [he])) d hd

private theorem relation_eq_singleton (cs : List Constraint) (a : List ℕ)
    (hrel : ∀ c ∈ cs, (a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2)
    (hone : ∀ c ∈ cs, c.2.2.length = 1) :
    ∀ c ∈ cs, c.2.2 = [(a.getD c.1 0, a.getD c.2.1 0)] := by
  intro c hc
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp (hone c hc)
  have hm := hrel c hc
  rw [hz, List.mem_singleton] at hm
  rw [hz, hm]

private theorem flatRelations_eq_values (cs : List Constraint) (a : List ℕ)
    (hrel : ∀ c ∈ cs, (a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2)
    (hone : ∀ c ∈ cs, c.2.2.length = 1) :
    cs.flatMap (fun c => c.2.2) =
      cs.map fun c => (a.getD c.1 0, a.getD c.2.1 0) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      rw [List.flatMap_cons, List.map_cons, relation_eq_singleton (c :: cs) a hrel hone c (by simp)]
      simp only [List.singleton_append, List.cons.injEq, true_and]
      exact ih (fun d hd => hrel d (List.mem_cons_of_mem c hd))
        (fun d hd => hone d (List.mem_cons_of_mem c hd))

private theorem constraintValues_decode {x : Bits} {cs : List Constraint} {a : List ℕ}
    (hdecode : bitDecode x = some cs)
    (hrel : ∀ c ∈ cs, (a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2)
    (hone : ∀ c ∈ cs, c.2.2.length = 1) :
    bitDecode (edgeProjection false (recordRelations x)) =
      some (cs.map fun c => a.getD c.1 0) := by
  have hr := recordRelations_decode hdecode
  have hp := edgeProjection_decode false hr
  rw [flatRelations_eq_values cs a hrel hone] at hp
  simpa [Function.comp_def] using hp

private theorem dropLast_eq_of_decode_labelCode {p b : Bits}
    (hdecode : bitDecode (α := ℕ) p = some (labelCode b))
    (hlast : p.getLast? = some true) : p.dropLast = b := by
  change some (Computability.decodeNat p) = some (labelCode b) at hdecode
  have hd := Option.some.inj hdecode
  have hcanon : Computability.encodeNat (Computability.decodeNat p) = p :=
    (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff p).2 (Or.inr hlast)
  rw [← hcanon, hd, labelCode_encode]
  simp

private theorem map_dropLast_eq_of_forall₂ {ps bs : List Bits}
    (hdecode : List.Forall₂
      (fun p b => bitDecode (α := ℕ) p = some (labelCode b)) ps bs)
    (hlast : ∀ p ∈ ps, p.getLast? = some true) :
    ps.map List.dropLast = bs := by
  induction hdecode with
  | nil => rfl
  | cons hp htail ih =>
      rw [List.map_cons]
      congr 1
      · exact dropLast_eq_of_decode_labelCode hp (hlast _ (by simp))
      · exact ih (fun p hp => hlast p (by simp [hp]))

private theorem labelLengths_eq_of_shape {labels tau : List Bits}
    (hshape : rawLabelShape (rawFrames labels) = rawLabelShape (rawFrames tau)) :
    labels.map List.length = tau.map List.length := by
  rw [rawFrames, rawFrames, rawLabelShape_frames, rawLabelShape_frames] at hshape
  change rawFrames (labels.map fun p => List.replicate p.length false) =
    rawFrames (tau.map fun p => List.replicate p.length false) at hshape
  have hblocks := congrArg undelimitBlocks hshape
  simp only [rawFrames_decode, Option.some.injEq] at hblocks
  have hlens := congrArg (List.map List.length) hblocks
  simpa only [List.map_map, List.length_replicate, Function.comp_def] using hlens

private def constraintPath (n : ℕ) (cs : List Constraint)
    (hbound : ∀ c ∈ cs, c.1 < n) : List (Fin n) :=
  cs.attach.map fun c => ⟨c.1.1, hbound c.1 c.2⟩

private theorem constraintPath_vals (n : ℕ) (cs : List Constraint)
    (hbound : ∀ c ∈ cs, c.1 < n) :
    (constraintPath n cs hbound).map Fin.val = cs.map Prod.fst := by
  unfold constraintPath
  rw [List.map_map]
  change cs.attach.map (fun c => c.val.1) = cs.map Prod.fst
  exact List.attach_map_val

private theorem constraintPath_labels (n : ℕ) (cs : List Constraint)
    (hbound : ∀ c ∈ cs, c.1 < n) (tau : List Bits) :
    (constraintPath n cs hbound).map (fun v => tau.getD v.val []) =
      cs.map fun c => tau.getD c.1 [] := by
  unfold constraintPath
  rw [List.map_map]
  change cs.attach.map (fun c => tau.getD c.val.1 []) =
    cs.map (fun c => tau.getD c.1 [])
  exact List.attach_map_val (l := cs) (f := fun c => tau.getD c.1 [])

private theorem decode_list_nat_append_frame {x p : Bits} {xs : List ℕ}
    (h : bitDecode x = some xs) :
    bitDecode (x ++ delimit p) = some (xs ++ [Computability.decodeNat p]) := by
  rcases bitDecode_list_frames h with ⟨ps, rfl, hps⟩
  rw [show rawFrames ps ++ delimit p = rawFrames (ps ++ [p]) by
    simp [rawFrames, List.map_append]]
  apply bitDecode_rawFrames_of_forall₂
  exact forall₂_append hps (by
    constructor
    · rfl
    · constructor)

private theorem decode_list_nat_prepend_frame {x p : Bits} {xs : List ℕ}
    (h : bitDecode x = some xs) :
    bitDecode (delimit p ++ x) = some (Computability.decodeNat p :: xs) := by
  rcases bitDecode_list_frames h with ⟨ps, rfl, hps⟩
  rw [show delimit p ++ rawFrames ps = rawFrames (p :: ps) by rfl]
  apply bitDecode_rawFrames_of_forall₂
  constructor
  · rfl
  · exact hps

private theorem forall₂_map_right {α β γ : Type*} {R : α → γ → Prop} {f : β → γ}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs (ys.map f)) :
    List.Forall₂ (fun x y => R x (f y)) xs ys := by
  induction ys generalizing xs with
  | nil =>
      simp only [List.map_nil] at h
      exact (List.forall₂_nil_right_iff.mp h).symm ▸ .nil
  | cons y ys ih =>
      simp only [List.map_cons] at h
      cases h with
      | cons hxy htail => exact .cons hxy (ih htail)

private theorem spellingCheck_sound {s : Bits} {tau : List Bits} {cs : List Constraint}
    {a : List ℕ} (hcs : bitDecode (witVertices s) = some cs)
    (ha : a = tau.map labelCode)
    (hrel : ∀ c ∈ cs, (a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2)
    (hone : ∀ c ∈ cs, c.2.2.length = 1)
    (hbound : ∀ c ∈ cs, c.1 < tau.length)
    (hcheck : spellingCheck s = true) :
    (cs.map fun c => tau.getD c.1 []).flatten = inputQuery s := by
  have hvalues := constraintValues_decode hcs hrel hone
  have hvalueMap : (cs.map fun c => a.getD c.1 0) =
      (cs.map fun c => tau.getD c.1 []).map labelCode := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c hc
    rw [ha, List.getD_eq_getElem _ _ (by simpa using hbound c hc), List.getElem_map]
    simp only [Function.comp_apply]
    rw [List.getD_eq_getElem _ _ (hbound c hc)]
  rw [hvalueMap] at hvalues
  rcases bitDecode_list_frames hvalues with ⟨ps, hraw, hdecode⟩
  have hdecode' := forall₂_map_right hdecode
  simp only [spellingCheck, Bool.and_eq_true, rawEq_iff] at hcheck
  rcases hcheck with ⟨hvalid, hspells⟩
  change validCodes (edgeProjection false (recordRelations (witVertices s))) = true at hvalid
  change dropCodeLast (edgeProjection false (recordRelations (witVertices s))) =
    inputQuery s at hspells
  rw [hraw] at hvalid hspells
  change validCodes (rawFrames ps) = true at hvalid
  rw [rawFrames, validCodes_frames] at hvalid
  change dropCodeLast (rawFrames ps) = inputQuery s at hspells
  rw [rawFrames, dropCode_frames] at hspells
  rw [map_dropLast_eq_of_forall₂ hdecode' hvalid] at hspells
  exact hspells

private theorem continuityCheck_sound {s : Bits}
    {csP csU csV : List Constraint} {aU aV : List ℕ}
    (hcsP : bitDecode (witVertices s) = some csP)
    (hcsU : bitDecode (witJointU s) = some csU)
    (hcsV : bitDecode (witJointV s) = some csV)
    (hrelU : ∀ c ∈ csU, (aU.getD c.1 0, aU.getD c.2.1 0) ∈ c.2.2)
    (hrelV : ∀ c ∈ csV, (aV.getD c.1 0, aV.getD c.2.1 0) ∈ c.2.2)
    (honeU : ∀ c ∈ csU, c.2.2.length = 1)
    (honeV : ∀ c ∈ csV, c.2.2.length = 1)
    (hjoint : jointIndexCheck s = true) (hcheck : continuityCheck s = true) :
    (csU.map fun c => aU.getD c.1 0) ++ [Computability.decodeNat (witLast s)] =
        csP.map Prod.fst ∧
      Computability.decodeNat (witFirst s) :: (csV.map fun c => aV.getD c.1 0) =
        csP.map Prod.fst ∧
      csU.map Prod.fst = csV.map Prod.fst := by
  have hvaluesU := constraintValues_decode hcsU hrelU honeU
  have hvaluesV := constraintValues_decode hcsV hrelV honeV
  have hindicesP := recordField_decode 0 hcsP
  have hindicesU := recordField_decode 0 hcsU
  have hindicesV := recordField_decode 0 hcsV
  have hleftDecode := decode_list_nat_append_frame hvaluesU (p := witLast s)
  have hrightDecode := decode_list_nat_prepend_frame hvaluesV (p := witFirst s)
  simp only [continuityCheck, Bool.and_eq_true, rawEq_iff] at hcheck
  rcases hcheck with ⟨hleft, hright⟩
  change jointValues false s ++ delimit (witLast s) =
    recordField 0 (witVertices s) at hleft
  change delimit (witFirst s) ++ jointValues true s =
    recordField 0 (witVertices s) at hright
  change edgeProjection false (recordRelations (witJointU s)) ++ delimit (witLast s) =
    recordField 0 (witVertices s) at hleft
  change delimit (witFirst s) ++ edgeProjection false (recordRelations (witJointV s)) =
    recordField 0 (witVertices s) at hright
  rw [hleft] at hleftDecode
  rw [hright] at hrightDecode
  have hleftValues := Option.some.inj (hleftDecode.symm.trans hindicesP)
  have hrightValues := Option.some.inj (hrightDecode.symm.trans hindicesP)
  simp only [jointIndexCheck, rawEq_iff] at hjoint
  rw [hjoint] at hindicesU
  have hindexValues := Option.some.inj (hindicesU.symm.trans hindicesV)
  exact ⟨hleftValues, hrightValues, hindexValues⟩

private theorem chain_of_continuity (edges : List (ℕ × ℕ))
    (csP csU csV : List Constraint) (aU aV : List ℕ) (last first : ℕ)
    (haU : aU = edges.map Prod.fst) (haV : aV = edges.map Prod.snd)
    (hboundU : ∀ c ∈ csU, c.1 < edges.length)
    (hboundV : ∀ c ∈ csV, c.1 < edges.length)
    (hleft : (csU.map fun c => aU.getD c.1 0) ++ [last] =
      csP.map Prod.fst)
    (hright : first :: (csV.map fun c => aV.getD c.1 0) =
      csP.map Prod.fst)
    (hindex : csU.map Prod.fst = csV.map Prod.fst) :
    (csP.map Prod.fst).IsChain (fun u v => (u, v) ∈ edges) := by
  rw [List.isChain_iff_getElem]
  intro j hj
  have hlenU : csU.length + 1 = csP.length := by
    have := congrArg List.length hleft
    simpa using this
  have hlenV : csV.length + 1 = csP.length := by
    have := congrArg List.length hright
    simpa [Nat.add_comm] using this
  have hjP : j + 1 < csP.length := by simpa using hj
  have hjU : j < csU.length := by omega
  have hjV : j < csV.length := by omega
  have hkEq : csU[j].1 = csV[j].1 := by
    have hk := congrArg (fun l : List ℕ => l.getD j 0) hindex
    rw [List.getD_eq_getElem _ _ (by simpa using hjU),
      List.getD_eq_getElem _ _ (by simpa using hjV),
      List.getElem_map, List.getElem_map] at hk
    exact hk
  have hkU := hboundU csU[j] (List.getElem_mem hjU)
  have hkV := hboundV csV[j] (List.getElem_mem hjV)
  have hjLeft : j < ((csU.map fun c => aU.getD c.1 0) ++ [last]).length := by
    simp only [List.length_append, List.length_map, List.length_singleton]
    omega
  have hjP0 : j < csP.length := by omega
  have huD := congrArg (fun l : List ℕ => l.getD j 0) hleft
  rw [List.getD_eq_getElem _ _ hjLeft,
    List.getElem_append_left (by simpa using hjU), List.getElem_map,
    haU, List.getD_eq_getElem _ _ (by simpa using hkU), List.getElem_map,
    List.getD_eq_getElem _ _ (by simpa using hjP0),
    List.getElem_map] at huD
  have hu : (csP.map Prod.fst)[j] = edges[csU[j].1].1 := by
    simpa only [List.getElem_map] using huD.symm
  have hvD := congrArg (fun l : List ℕ => l.getD (j + 1) 0) hright
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_cons, List.length_map]; omega),
    List.getElem_cons_succ, List.getElem_map,
    haV, List.getD_eq_getElem _ _ (by simpa using hkV), List.getElem_map,
    List.getD_eq_getElem _ _ hj, List.getElem_map] at hvD
  have hv : (csP.map Prod.fst)[j + 1] = edges[csV[j].1].2 := by
    simpa only [List.getElem_map] using hvD.symm
  rw [hu, hv]
  simpa only [hkEq, Prod.eta] using List.getElem_mem hkV

private theorem accepted_isCompatible (x w : Bits)
    (h : binaryCompatibilityVerifier (x, w) = true) :
    ∃ i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool,
      bitDecode x = some i ∧
        Domains.Biology.ComputationalBiology.StringToGraphMatching.IsCompatibleInstance i := by
  let s := bitEncode (x, w)
  have hs : verifyRaw s = true := by simpa [s, binaryCompatibilityVerifier] using h
  simp only [verifyRaw, Bool.and_eq_true] at hs
  rcases hs with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsyntax, hsize⟩, hedgeCsp⟩, hedgeRound⟩, hedgeProj⟩,
      hlabelCsp⟩, hend0⟩, hend1⟩, hjoint⟩, hrelations⟩, hpath⟩
  simp only [syntaxChecks, Bool.and_eq_true, rawEq_iff] at hsyntax
  rcases hsyntax with
    ⟨⟨⟨⟨⟨⟨hinput, hwitness⟩, hlabelsRaw⟩, hqueryRaw⟩, horigSome⟩,
      htauSome⟩, hedgeSyntax⟩
  cases horig : undelimitBlocks (witOrig s) with
  | none => simp [horig] at horigSome
  | some labels =>
      cases htau : undelimitBlocks (witTau s) with
      | none => simp [htau] at htauSome
      | some tau =>
          have horigRaw := undelimitBlocks_eq_some_raw horig
          have htauRaw := undelimitBlocks_eq_some_raw htau
          have hedgeParts := cspCheck_parts (zeroDomains s) (witEdgeBounds s)
            (zeroAssignment s) (by simpa [edgeBoundCsp] using hedgeCsp)
          rcases hedgeParts with
            ⟨dsE, csE, aE, hdsE, hcsE, haE, hwfE, hlenE, hdomE, hrelE⟩
          let edges := csE.map fun c => (c.1, c.2.1)
          have hedgeEq : inputEdges s = constraintEdges (witEdgeBounds s) := by
            simpa only [edgeRoundTripCheck, rawEq_iff] using hedgeRound
          have hdecodeEdges : bitDecode (inputEdges s) = some edges := by
            rw [hedgeEq]
            exact constraintEdges_decode hcsE
          have hlabelParts := cspCheck_parts (labelDomains s) (witVertices s)
            (labelAssignment s) (by simpa [labelCsp] using hlabelCsp)
          rcases hlabelParts with
            ⟨dsP, csP, aP, hdsP, hcsP, haP, hwfP, hlenP, hdomP, hrelP⟩
          have hpartsU := cspCheck_parts (endpointDomains false s) (witJointU s)
            (endpointAssignment false s) (by simpa [endpointCsp] using hend0)
          rcases hpartsU with
            ⟨dsU, csU, aU, hdsU, hcsU, haU, hwfU, hlenU, hdomU, hrelU⟩
          have hpartsV := cspCheck_parts (endpointDomains true s) (witJointV s)
            (endpointAssignment true s) (by simpa [endpointCsp] using hend1)
          rcases hpartsV with
            ⟨dsV, csV, aV, hdsV, hcsV, haV, hwfV, hlenV, hdomV, hrelV⟩
          simp only [relationChecks, Bool.and_eq_true] at hrelations
          rcases hrelations with ⟨⟨hcountP, hcountU⟩, hcountV⟩
          have honeP := relation_lengths_one csP
            (relationCountCheck_sound hcsP hcountP)
            (fun c hc => by
              have hm := hrelP c hc
              cases hr : c.2.2 with
              | nil => simp [hr] at hm
              | cons r rs => simp)
          have honeU := relation_lengths_one csU
            (relationCountCheck_sound hcsU hcountU)
            (fun c hc => by
              have hm := hrelU c hc
              cases hr : c.2.2 with
              | nil => simp [hr] at hm
              | cons r rs => simp)
          have honeV := relation_lengths_one csV
            (relationCountCheck_sound hcsV hcountV)
            (fun c hc => by
              have hm := hrelV c hc
              cases hr : c.2.2 with
              | nil => simp [hr] at hm
              | cons r rs => simp)
          have haPCanon : bitDecode (labelAssignment s) = some (tau.map labelCode) := by
            unfold labelAssignment
            rw [htauRaw, labelTable_rawFrames, bitDecode_bitEncode]
          have haPEq : aP = tau.map labelCode :=
            Option.some.inj (haP.symm.trans haPCanon)
          have haUCanon : bitDecode (endpointAssignment false s) =
              some (edges.map Prod.fst) := by
            unfold endpointAssignment
            simpa [edges] using edgeProjection_decode false hdecodeEdges
          have haVCanon : bitDecode (endpointAssignment true s) =
              some (edges.map Prod.snd) := by
            unfold endpointAssignment
            simpa [edges] using edgeProjection_decode true hdecodeEdges
          have haUEq : aU = edges.map Prod.fst :=
            Option.some.inj (haU.symm.trans haUCanon)
          have haVEq : aV = edges.map Prod.snd :=
            Option.some.inj (haV.symm.trans haVCanon)
          have hsize' := hsize
          simp only [sizeShapeChecks, Bool.and_eq_true, rawEq_iff] at hsize'
          rcases hsize' with ⟨hcountLabels, hshape⟩
          rw [horigRaw, htauRaw] at hshape
          have hlengths := labelLengths_eq_of_shape hshape
          let n := Computability.decodeNat (inputNat s)
          have hlenLabels : labels.length = n := by
            rw [horigRaw] at hcountLabels
            change countGuard (inputNat s, (labels.map delimit).flatten) = true at hcountLabels
            rw [countGuard_spec] at hcountLabels
            exact hcountLabels
          have hlenTau : tau.length = n := by
            have hl := congrArg List.length hlengths
            simp only [List.length_map] at hl
            omega
          let query := inputQuery s
          have hdecodeLabels : bitDecode (inputLabels s) = some labels := by
            rw [hlabelsRaw, horigRaw]
            change bitDecode (encodeRawLabels ((labels.map delimit).flatten)) = some labels
            rw [encodeRawLabels_frames, bitDecode_bitEncode]
          have hdecodeQuery : bitDecode (inputQueryEnc s) = some query := by
            rw [hqueryRaw, encodeRawBits_eq, bitDecode_bitEncode]
          have hdecodeNat : bitDecode (inputNat s) = some n := by rfl
          have hxRaw : inputRaw s = x := by simpa [s] using inputRaw_pair x w
          have hxRebuild : x = rebuildInput s := hxRaw.symm.trans hinput
          let i : CompatibilityInstance Bool :=
            (n, edges, labels, query)
          have hdecodeI : bitDecode x = some i := by
            rw [hxRebuild]
            unfold rebuildInput
            apply (bitDecode_delimit_pair _ _ n (edges, labels, query)).2
            refine ⟨hdecodeNat, ?_⟩
            apply (bitDecode_delimit_pair _ _ edges (labels, query)).2
            refine ⟨hdecodeEdges, ?_⟩
            exact (bitDecode_delimit_pair _ _ labels query).2 ⟨hdecodeLabels, hdecodeQuery⟩
          obtain ⟨i₀, hdecodeI₀, hwfI₀⟩ := accepted_decodes_input x w h
          have hi₀ : i₀ = i := Option.some.inj (hdecodeI₀.symm.trans hdecodeI)
          have hwfI :
              Domains.Biology.ComputationalBiology.StringToGraphMatching.WellFormedInstance i := by
            simpa [hi₀] using hwfI₀
          have hboundP : ∀ c ∈ csP, c.1 < n := by
            intro c hc
            have hb := (hwfP c hc).1
            rw [← hlenP, haPEq] at hb
            simp only [List.length_map] at hb
            omega
          have hboundTau : ∀ c ∈ csP, c.1 < tau.length := by
            intro c hc
            rw [hlenTau]
            exact hboundP c hc
          have hboundU : ∀ c ∈ csU, c.1 < edges.length := by
            intro c hc
            have hb := (hwfU c hc).1
            rw [← hlenU, haUEq] at hb
            simpa using hb
          have hboundV : ∀ c ∈ csV, c.1 < edges.length := by
            intro c hc
            have hb := (hwfV c hc).1
            rw [← hlenV, haVEq] at hb
            simpa using hb
          let tauFn : Fin n → Bits := fun v => tau.getD v.val []
          have hlabelEdit :
              Domains.Biology.ComputationalBiology.StringToGraphMatching.IsLabelEdit
                (Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceLabel i)
                tauFn := by
            intro v
            have hvN : v.val < n := by simp [i]
            have hvLabels : v.val < labels.length := by omega
            have hvTau : v.val < tau.length := by omega
            have hg := congrArg (fun l : List ℕ => l.getD v.val 0) hlengths
            rw [List.getD_eq_getElem _ _ (by simpa using hvLabels),
              List.getD_eq_getElem _ _ (by simpa using hvTau),
              List.getElem_map, List.getElem_map] at hg
            change (tau.getD v.val []).length = (labels.getD v.val []).length
            rw [List.getD_eq_getElem _ _ hvTau, List.getD_eq_getElem _ _ hvLabels]
            exact hg.symm
          refine ⟨i, hdecodeI, hwfI, ?_⟩
          simp only [pathCheck, Bool.or_eq_true] at hpath
          rcases hpath with hempty | hnonempty
          · simp only [emptyPathCheck, Bool.and_eq_true] at hempty
            rcases hempty with ⟨⟨⟨hverticesEmpty, hjointUEmpty⟩, hjointVEmpty⟩,
              hqueryEmpty⟩
            have hqueryNil : query = [] := by
              cases hq : inputQuery s with
              | nil => simpa [query] using hq
              | cons b q => simp [hq] at hqueryEmpty
            refine ⟨[], ?_, tauFn, hlabelEdit, ?_⟩
            · simp [Domains.Biology.ComputationalBiology.StringToGraphMatching.IsPath]
            · simp [Domains.Biology.ComputationalBiology.StringToGraphMatching.spell, i,
                hqueryNil]
          · simp only [nonemptyPathCheck, Bool.and_eq_true] at hnonempty
            rcases hnonempty with ⟨hspelling, hcontinuity⟩
            let q := constraintPath n csP hboundP
            have hspellRecords := spellingCheck_sound hcsP haPEq hrelP honeP
              hboundTau hspelling
            have hspell : (q.map tauFn).flatten = query := by
              rw [constraintPath_labels n csP hboundP tau]
              exact hspellRecords
            have hcont := continuityCheck_sound hcsP hcsU hcsV hrelU hrelV
              honeU honeV hjoint hcontinuity
            have hchainVals := chain_of_continuity edges csP csU csV aU aV
              (Computability.decodeNat (witLast s)) (Computability.decodeNat (witFirst s))
              haUEq haVEq hboundU hboundV hcont.1 hcont.2.1 hcont.2.2
            rw [← constraintPath_vals n csP hboundP] at hchainVals
            have hchain := (List.isChain_map Fin.val).mp hchainVals
            refine ⟨q, ?_, tauFn, hlabelEdit, hspell⟩
            simpa [Domains.Biology.ComputationalBiology.StringToGraphMatching.IsPath,
              Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceGraph, i]
              using hchain

private theorem mem_of_mapM_some {α β : Type*} (f : α → Option β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h => by
      have hy : ys = [] := Option.some.inj h.symm
      subst ys
      simp
  | x :: xs, ys, h => by
      simp only [List.mapM_cons] at h
      cases hx : f x with
      | none => simp [hx] at h
      | some z =>
          cases hs : xs.mapM f with
          | none => simp [hx, hs] at h
          | some zs =>
              have hy : z :: zs = ys := by simpa [hx, hs] using h
              subst ys
              intro y hy
              rcases List.mem_cons.1 hy with rfl | hy
              · exact ⟨x, by simp, hx⟩
              · obtain ⟨a, ha, hfa⟩ := mem_of_mapM_some f hs y hy
                exact ⟨a, by simp [ha], hfa⟩

private theorem member_length_le_flatten {α : Type*} {xs : List (List α)} {x : List α}
    (hx : x ∈ xs) : x.length ≤ xs.flatten.length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · simpa using (ih hx).trans (Nat.le_add_left _ _)

private theorem decoded_nested_bool_element_length_le {x : Bits}
    {ls : List Bits} (h : bitDecode x = some ls) :
    ∀ l ∈ ls, l.length ≤ x.length := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some ls at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  intro l hl
  obtain ⟨b, hbmem, hbl⟩ := mem_of_mapM_some bitDecode hm l hl
  have hlen := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hbl
  have hseg : b.length ≤ ((bs.map delimit).flatten).length := by
    have hmem : delimit b ∈ bs.map delimit := List.mem_map.mpr ⟨b, hbmem, rfl⟩
    have hflat := member_length_le_flatten hmem
    have hbdel : b.length ≤ (delimit b).length := by
      rw [length_delimit]
      omega
    exact hbdel.trans hflat
  rw [undelimitBlocks_eq_some_raw hb]
  exact hlen.trans hseg

private theorem decoded_instance_bounds {x : Bits}
    {i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool}
    (hd : bitDecode x = some i)
    (hwell : Domains.Biology.ComputationalBiology.StringToGraphMatching.WellFormedInstance i) :
    i.1 ≤ x.length ∧ i.2.1.length ≤ x.length ∧ i.2.2.2.length ≤ x.length ∧
      ∀ l ∈ i.2.2.1, l.length ≤ x.length := by
  obtain ⟨pn, r1, hx, -, hr1⟩ := decoded_pair_parts hd
  obtain ⟨pe, r2, hr, hedges, hr2⟩ := decoded_pair_parts hr1
  obtain ⟨pl, ps, hr', hlabs, hquery⟩ := decoded_pair_parts hr2
  have hpe : pe.length ≤ x.length := by
    rw [hx, hr, hr', List.length_append, List.length_append, List.length_append,
      length_delimit, length_delimit, length_delimit]
    omega
  have hpl : pl.length ≤ x.length := by
    rw [hx, hr, hr', List.length_append, List.length_append, List.length_append,
      length_delimit, length_delimit, length_delimit]
    omega
  have hps : ps.length ≤ x.length := by
    rw [hx, hr, hr', List.length_append, List.length_append, List.length_append,
      length_delimit, length_delimit, length_delimit]
    omega
  have hnlabels := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hlabs
  have hedgesLen := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hedges
  have hsqlen := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hquery
  refine ⟨hwell.1 ▸ hnlabels.trans hpl, hedgesLen.trans hpe, hsqlen.trans hps, ?_⟩
  intro l hl
  exact (decoded_nested_bool_element_length_le hlabs l hl).trans hpl

private theorem rawFrames_length_le (xs : List Bits) (N : ℕ)
    (hlen : xs.length ≤ N) (heach : ∀ x ∈ xs, x.length ≤ N) :
    (rawFrames xs).length ≤ N * (2 * N + 1) := by
  have h : (rawFrames xs).length ≤ xs.length * (2 * N + 1) := by
    clear hlen
    unfold rawFrames
    induction xs with
    | nil => simp
    | cons x xs ih =>
        have hx := heach x (by simp)
        have ht := ih (fun y hy => heach y (by simp [hy]))
        change (delimit x ++ (xs.map delimit).flatten).length ≤
          (xs.length + 1) * (2 * N + 1)
        simp only [List.length_append, length_delimit]
        rw [Nat.add_mul, Nat.one_mul]
        omega
  exact h.trans (Nat.mul_le_mul_right _ hlen)

private theorem constraint_encode_length_le (c : Constraint) (N : ℕ)
    (hu : (Computability.encodeNat c.1).length ≤ N)
    (hv : (Computability.encodeNat c.2.1).length ≤ N)
    (hlen : c.2.2.length = 1)
    (hr : ∀ r ∈ c.2.2, (Computability.encodeNat r.1).length ≤ N ∧
      (Computability.encodeNat r.2).length ≤ N) :
    (bitEncode c).length ≤ 10 * N + 5 := by
  rcases c with ⟨u, v, rs⟩
  obtain ⟨r, rfl⟩ := List.length_eq_one_iff.mp hlen
  rcases r with ⟨a, b⟩
  have hab := hr (a, b) (by simp)
  have hu' : (Computability.encodeNat u).length ≤ N := by simpa using hu
  have hv' : (Computability.encodeNat v).length ≤ N := by simpa using hv
  have ha' : (Computability.encodeNat a).length ≤ N := by simpa using hab.1
  have hb' : (Computability.encodeNat b).length ≤ N := by simpa using hab.2
  rw [show bitEncode (u, v, [(a, b)]) =
    delimit (bitEncode u) ++ bitEncode (v, [(a, b)]) by rfl]
  rw [show bitEncode (v, [(a, b)]) =
    delimit (bitEncode v) ++ bitEncode [(a, b)] by rfl]
  rw [bitEncode_list_frames]
  change (delimit (bitEncode u) ++
    (delimit (bitEncode v) ++ rawFrames [bitEncode (a, b)])).length ≤ _
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b by rfl]
  simp only [rawFrames, List.map_singleton, List.flatten_singleton,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, List.length_append, length_delimit]
  omega

private theorem constraints_encode_length_le (cs : List Constraint) (count N : ℕ)
    (hcount : cs.length ≤ count)
    (hfields : ∀ c ∈ cs,
      (Computability.encodeNat c.1).length ≤ N ∧
      (Computability.encodeNat c.2.1).length ≤ N ∧ c.2.2.length = 1 ∧
      ∀ r ∈ c.2.2, (Computability.encodeNat r.1).length ≤ N ∧
        (Computability.encodeNat r.2).length ≤ N) :
    (bitEncode cs).length ≤ count * (20 * N + 11) := by
  have h : (bitEncode cs).length ≤ cs.length * (20 * N + 11) := by
    clear hcount
    induction cs with
    | nil =>
        change ((List.map delimit (List.map bitEncode ([] : List Constraint))).flatten).length ≤ _
        simp
    | cons c cs ih =>
        have hc := hfields c (by simp)
        have hcLen := constraint_encode_length_le c N hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
        have ht := ih (fun d hd => hfields d (by simp [hd]))
        change (delimit (bitEncode c) ++ bitEncode cs).length ≤
          (cs.length + 1) * (20 * N + 11)
        simp only [List.length_append, length_delimit]
        rw [Nat.add_mul, Nat.one_mul]
        omega
  exact h.trans (Nat.mul_le_mul_right _ hcount)

private theorem bitEncode_bits_length (x : Bits) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
      change (delimit [b] ++ bitEncode x).length = _
      simp only [List.length_append, length_delimit,
        List.length_nil, List.length_cons, ih]
      omega

private theorem verifierCertificate_encode_length_le (c : VerifierCertificate) :
    (bitEncode c).length ≤
      6 * (c.1.length + c.2.1.length + c.2.2.1.length + c.2.2.2.1.length +
        c.2.2.2.2.1.length + c.2.2.2.2.2.1.length + c.2.2.2.2.2.2.1.length +
        c.2.2.2.2.2.2.2.length) + 7 := by
  rcases c with ⟨a, b, c, d, e, f, g, h⟩
  change (delimit (bitEncode a) ++ (delimit (bitEncode b) ++
    (delimit (bitEncode c) ++ (delimit (bitEncode d) ++
      (delimit (bitEncode e) ++ (delimit (bitEncode f) ++
        (delimit (bitEncode g) ++ bitEncode h))))))).length ≤ _
  simp only [List.length_append, length_delimit, bitEncode_bits_length]
  omega

private theorem adjacentPairs_length_le {α : Type*} :
    ∀ xs : List α, (adjacentPairs xs).length ≤ xs.length
  | [] => by simp [adjacentPairs]
  | [_] => by simp [adjacentPairs]
  | a :: b :: xs => by
      simp only [adjacentPairs, List.length_cons]
      have h := adjacentPairs_length_le (b :: xs)
      simp only [List.length_cons] at h
      omega

private def certificateBound (N : ℕ) : ℕ :=
  6 * (2 * N * (2 * N + 1) + N * (20 * (N + 1) + 11) +
    3 * (N * (N + 1)) * (20 * (N + 1) + 11) + 2 * N) + 7

private noncomputable def certificatePolynomial : Polynomial ℕ :=
  Polynomial.C 6 *
    (Polynomial.C 2 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1) +
      Polynomial.X * (Polynomial.C 20 * (Polynomial.X + 1) + 11) +
      Polynomial.C 3 * (Polynomial.X * (Polynomial.X + 1)) *
        (Polynomial.C 20 * (Polynomial.X + 1) + 11) +
      Polynomial.C 2 * Polynomial.X) + 7

private theorem certificatePolynomial_eval (N : ℕ) :
    certificatePolynomial.eval N = certificateBound N := by
  simp [certificatePolynomial, certificateBound]

private def rawEdgeConstraintPayload (p : Bits) : Bits :=
  match undelimit p with
  | none => []
  | some (u, v) => delimit u ++ delimit v ++ bitEncode [(0, 0)]

private def rawEdgeBoundConstraints (ps : List Bits) : Bits :=
  rawFrames (ps.map rawEdgeConstraintPayload)

private theorem rawEdgeConstraintPayload_of_decode {p : Bits} {e : ℕ × ℕ}
    (h : bitDecode p = some e) :
    ∃ u v, p = delimit u ++ v ∧ bitDecode u = some e.1 ∧ bitDecode v = some e.2 ∧
      rawEdgeConstraintPayload p = delimit u ++ delimit v ++ bitEncode [(0, 0)] := by
  rcases bitDecode_pair_frame h with ⟨u, v, hp, hu, hv⟩
  refine ⟨u, v, hp, hu, hv, ?_⟩
  rw [rawEdgeConstraintPayload, hp, undelimit_delimit]

private theorem rawEdgeBoundConstraints_spec {ps : List Bits} {es : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun p e => bitDecode p = some e) ps es) :
    bitDecode (rawEdgeBoundConstraints ps) = some (edgeBoundConstraints es) ∧
      constraintEdges (rawEdgeBoundConstraints ps) = rawFrames ps ∧
      recordField 0 (rawEdgeBoundConstraints ps) = edgeProjection false (rawFrames ps) ∧
      recordField 1 (rawEdgeBoundConstraints ps) = edgeProjection true (rawFrames ps) := by
  induction h with
  | nil =>
      refine ⟨?_, rfl, rfl, rfl⟩
      change bitDecode (rawFrames []) = some ([] : List Constraint)
      exact bitDecode_rawFrames_of_forall₂ .nil
  | cons hp htail ih =>
      rename_i p e ps es
      rcases rawEdgeConstraintPayload_of_decode hp with ⟨u, v, hpraw, hu, hv, hcraw⟩
      rcases ih with ⟨hdec, hround, hfirst, hsecond⟩
      have hhead : bitDecode (rawEdgeConstraintPayload p) =
          some (e.1, e.2, [(0, 0)]) := by
        rw [hcraw, List.append_assoc]
        apply (bitDecode_delimit_pair _ _ e.1 (e.2, [(0, 0)])).2
        refine ⟨hu, ?_⟩
        apply (bitDecode_delimit_pair _ _ e.2 [(0, 0)]).2
        exact ⟨hv, bitDecode_bitEncode _⟩
      constructor
      · unfold rawEdgeBoundConstraints
        rw [List.map_cons]
        change (undelimitBlocks (rawFrames (rawEdgeConstraintPayload p ::
          ps.map rawEdgeConstraintPayload))).bind (fun qs => qs.mapM bitDecode) = _
        rw [rawFrames_decode]
        simp only [Option.bind_some, List.mapM_cons, hhead]
        change (undelimitBlocks (rawFrames (ps.map rawEdgeConstraintPayload))).bind
          (fun qs => qs.mapM bitDecode) = some (edgeBoundConstraints es) at hdec
        rw [rawFrames_decode] at hdec
        simp only [Option.bind_some] at hdec
        rw [hdec]
        rfl
      · constructor
        · unfold rawEdgeBoundConstraints at hround ⊢
          rw [List.map_cons]
          change constraintEdges (delimit (rawEdgeConstraintPayload p) ++
            rawFrames (ps.map rawEdgeConstraintPayload)) = rawFrames (p :: ps)
          rw [hcraw, constraintEdges_frame, hround, hpraw]
          rfl
        · constructor
          · unfold rawEdgeBoundConstraints at hfirst ⊢
            rw [List.map_cons]
            change recordField 0 (delimit (rawEdgeConstraintPayload p) ++
              rawFrames (ps.map rawEdgeConstraintPayload)) =
                edgeProjection false (rawFrames (p :: ps))
            rw [hcraw, recordFieldFirst_frame, hfirst]
            change delimit u ++ edgeProjection false (rawFrames ps) =
              edgeProjection false (delimit p ++ rawFrames ps)
            rw [hpraw, edgeProjectionFirst_frame]
          · unfold rawEdgeBoundConstraints at hsecond ⊢
            rw [List.map_cons]
            change recordField 1 (delimit (rawEdgeConstraintPayload p) ++
              rawFrames (ps.map rawEdgeConstraintPayload)) =
                edgeProjection true (rawFrames (p :: ps))
            rw [hcraw, recordFieldSecond_frame, hsecond]
            change delimit v ++ edgeProjection true (rawFrames ps) =
              edgeProjection true (delimit p ++ rawFrames ps)
            rw [hpraw, edgeProjectionSecond_frame]

private theorem bool_decode_eq_singleton {p : Bits} {b : Bool}
    (h : bitDecode p = some b) : p = [b] := by
  cases p with
  | nil => simp [bitDecode] at h
  | cons a p =>
      cases p with
      | nil =>
          change some a = some b at h
          rw [Option.some.inj h]
      | cons a' p => simp [bitDecode] at h

private theorem decoded_bool_list_eq_encode {x : Bits} {bs : List Bool}
    (h : bitDecode x = some bs) : x = bitEncode bs := by
  rcases bitDecode_list_frames h with ⟨ps, rfl, hps⟩
  clear h
  have hp : ps = bs.map (fun b => [b]) := by
    induction hps with
    | nil => rfl
    | cons hhead htail ih =>
        rw [bool_decode_eq_singleton hhead, ih]
        rfl
  rw [hp, bitEncode_list_frames]
  change rawFrames (bs.map fun b => [b]) = rawFrames (bs.map bitEncode)
  congr 2

private theorem decoded_labels_eq_encode {x : Bits} {labels : List Bits}
    (h : bitDecode x = some labels) : x = bitEncode labels := by
  rcases bitDecode_list_frames h with ⟨ps, rfl, hps⟩
  clear h
  have hp : ps = labels.map bitEncode := by
    induction hps with
    | nil => rfl
    | cons hhead htail ih =>
        rw [decoded_bool_list_eq_encode hhead, ih]
        rfl
  rw [hp, bitEncode_list_frames]

private theorem edgeSyntax_of_forall₂ {ps : List Bits} {es : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun p e => bitDecode p = some e) ps es) :
    edgeSyntax (rawFrames ps) = true := by
  induction h with
  | nil => rfl
  | cons hp htail ih =>
      rcases bitDecode_pair_frame hp with ⟨u, v, rfl, hu, hv⟩
      change edgeSyntax (delimit (delimit u ++ v) ++ rawFrames _) = true
      rw [edgeSyntax_frame]
      exact ih

private theorem singletonDomains_decode {x : Bits} {a : List ℕ}
    (h : bitDecode x = some a) :
    bitDecode (singletonDomains x) = some (a.map fun n => [n]) := by
  rcases bitDecode_list_frames h with ⟨ps, rfl, hps⟩
  clear h
  rw [rawFrames, singletonDomains_frames]
  apply bitDecode_rawFrames_of_forall₂
  induction hps with
  | nil => exact .nil
  | cons hp htail ih =>
      rename_i p n ps ns
      constructor
      · have hh : bitDecode (α := List ℕ) (rawFrames [p]) = some [n] :=
          bitDecode_rawFrames_of_forall₂ (.cons hp .nil)
        simpa [rawFrames] using hh
      · exact ih

private theorem cspCheck_of_decode {domains constraints assignment : Bits}
    {ds : List (List ℕ)} {cs : List Constraint} {a : List ℕ}
    (hds : bitDecode domains = some ds) (hcs : bitDecode constraints = some cs)
    (ha : bitDecode assignment = some a)
    (hwell : MetaMathlibExt.Complexity.NPComplete.BinaryCsp.WellFormed (ds, cs))
    (hlen : a.length = ds.length)
    (hdom : ∀ d < ds.length, a.getD d 0 ∈ ds.getD d [])
    (hrel : ∀ c ∈ cs, (a.getD c.1 0, a.getD c.2.1 0) ∈ c.2.2) :
    CspVerify.cspCheck (cspInstance domains constraints) assignment = true := by
  rw [CspVerify.cspCheck_iff]
  refine ⟨(ds, cs), a, ?_, ha, hwell, hlen, hdom, hrel⟩
  unfold cspInstance
  exact (bitDecode_delimit_pair domains constraints ds cs).2 ⟨hds, hcs⟩

private def rawCertificate {n : ℕ} (labels : List Bits) (tau : Fin n → Bits)
    (edgeBounds : Bits) (es : List (ℕ × ℕ)) (q : List (Fin n)) : VerifierCertificate :=
  (rawFrames labels,
    rawFrames (List.ofFn tau),
    edgeBounds,
    bitEncode (vertexConstraints tau q),
    bitEncode (jointConstraints false es q),
    bitEncode (jointConstraints true es q),
    lastVertex q,
    firstVertex q)

private theorem inputFields_raw (x w pn pe : Bits) (labels : List Bits) (query : Bits)
    (hx : x = delimit pn ++ (delimit pe ++
      (delimit (bitEncode labels) ++ bitEncode query))) :
    let s := bitEncode (x, w)
    inputNat s = pn ∧ inputEdges s = pe ∧ inputLabels s = bitEncode labels ∧
      inputQueryEnc s = bitEncode query ∧ inputQuery s = query := by
  dsimp
  simp only [inputNat, inputRest₁, inputEdges, inputRest₂, inputLabels,
    inputQueryEnc, inputQuery, inputRaw_pair, hx, field_delimit,
    Bool.false_eq_true, ↓reduceIte, unframeBits_encode,
    List.nil_append, List.append_nil]
  simp

private theorem endpointCsp_raw (right : Bool) (pe : Bits) (es : List (ℕ × ℕ))
    {n : ℕ} (q : List (Fin n)) (hpe : bitDecode pe = some es)
    (hchain : q.IsChain (fun a b => (a.val, b.val) ∈ es)) :
    CspVerify.cspCheck
      (cspInstance (singletonDomains (edgeProjection right pe))
        (bitEncode (jointConstraints right es q)))
      (edgeProjection right pe) = true := by
  let a := es.map fun e => if right then e.2 else e.1
  have ha : bitDecode (edgeProjection right pe) = some a := edgeProjection_decode right hpe
  apply cspCheck_of_decode (singletonDomains_decode ha) (bitDecode_bitEncode _) ha
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have hm := adjacentPairs_mem hchain p hp
    have hi := List.idxOf_lt_length_of_mem hm
    simpa [a, jointConstraints,
      MetaMathlibExt.Complexity.NPComplete.BinaryCsp.WellFormed] using And.intro hi hi
  · simp [a]
  · intro d hd
    have hda : d < a.length := by simpa [a] using hd
    rw [List.getD_eq_getElem a 0 hda,
      List.getD_eq_getElem (a.map fun n => [n]) [] hd, List.getElem_map]
    simp
  · intro c hc
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
    have hm := adjacentPairs_mem hchain p hp
    cases right
    · have hg := map_getD_idxOf es (p.1.val, p.2.val) hm (fun e => e.1) 0
      simpa [a, jointConstraints] using hg
    · have hg := map_getD_idxOf es (p.1.val, p.2.val) hm (fun e => e.2) 0
      simpa [a, jointConstraints] using hg

private theorem edgeBoundCsp_raw (labels : List Bits) (es : List (ℕ × ℕ))
    (edgeBounds : Bits) (hdecode : bitDecode edgeBounds = some (edgeBoundConstraints es))
    (hbound : ∀ e ∈ es, e.1 < labels.length ∧ e.2 < labels.length) :
    CspVerify.cspCheck
      (cspInstance (marks (delimit [false]) (rawFrames labels)) edgeBounds)
      (marks [false] (rawFrames labels)) = true := by
  have hds : bitDecode (marks (delimit [false]) (rawFrames labels)) =
      some (List.replicate labels.length [0]) := by
    rw [zeroDomains_rawFrames, bitDecode_bitEncode]
  have ha : bitDecode (marks [false] (rawFrames labels)) =
      some (List.replicate labels.length 0) := by
    rw [zeroAssignment_rawFrames, bitDecode_bitEncode]
  apply cspCheck_of_decode hds hdecode ha
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    simpa [edgeBoundConstraints,
      MetaMathlibExt.Complexity.NPComplete.BinaryCsp.WellFormed] using hbound e he
  · simp
  · intro d hd
    have hdn : d < labels.length := by simpa using hd
    rw [List.getD_eq_getElem (List.replicate labels.length 0) 0 (by simpa using hdn),
      List.getD_eq_getElem (List.replicate labels.length [0]) [] hd]
    simp
  · intro c hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    have hb := hbound e he
    simp [hb.1, hb.2]

private theorem labelCsp_raw {n : ℕ} (tau : Fin n → Bits) (q : List (Fin n)) :
    CspVerify.cspCheck
      (cspInstance (singletonDomains (labelTable (rawFrames (List.ofFn tau))))
        (bitEncode (vertexConstraints tau q)))
      (labelTable (rawFrames (List.ofFn tau))) = true := by
  rw [labelTable_rawFrames, singletonDomains_encode, cspInstance_encode]
  let a := (List.ofFn tau).map labelCode
  apply cspCheck_singletons
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    simp
  · intro c hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    have hget : a.getD v.val 0 = labelCode (tau v) := by
      rw [List.getD_eq_getElem _ _ (by simp [a]), List.getElem_map, List.getElem_ofFn]
    simp

private theorem raw_syntaxChecks {n : ℕ} (x pn pe : Bits) (edgePs : List Bits)
    (es : List (ℕ × ℕ)) (labels : List Bits) (query : Bits) (tau : Fin n → Bits)
    (edgeBounds : Bits) (q : List (Fin n))
    (hx : x = delimit pn ++ (delimit pe ++ (delimit (bitEncode labels) ++ bitEncode query)))
    (hpeRaw : pe = rawFrames edgePs)
    (hpeDecode : List.Forall₂ (fun p e => bitDecode p = some e) edgePs es) :
    let c := rawCertificate labels tau edgeBounds es q
    syntaxChecks (bitEncode (x, bitEncode c)) = true := by
  dsimp only
  let c := rawCertificate labels tau edgeBounds es q
  let s := bitEncode (x, bitEncode c)
  change syntaxChecks s = true
  have hi := inputFields_raw x (bitEncode c) pn pe labels query hx
  have hw := witnessFields_encode x c
  rcases hi with ⟨hn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  change inputNat s = pn at hn
  change inputEdges s = pe at he
  change inputLabels s = bitEncode labels at hl
  change inputQueryEnc s = bitEncode query at hqe
  change inputQuery s = query at hq
  change witOrig s = rawFrames labels at ho
  change witTau s = rawFrames (List.ofFn tau) at ht
  change witEdgeBounds s = edgeBounds at heb
  change witVertices s = bitEncode (vertexConstraints tau q) at hv
  change witJointU s = bitEncode (jointConstraints false es q) at hju
  change witJointV s = bitEncode (jointConstraints true es q) at hjv
  change witLast s = lastVertex q at hz
  change witFirst s = firstVertex q at hy
  simp only [syntaxChecks, Bool.and_eq_true, rawEq_iff]
  have h1 : inputRaw s = rebuildInput s := by
    rw [show inputRaw s = x by simp [s, inputRaw_pair]]
    simp only [rebuildInput, hn, he, hl, hqe]
    exact hx
  have h2 : witnessRaw s = rebuildWitness s := by
    rw [show witnessRaw s = bitEncode c by simp [s, witnessRaw_pair]]
    simp only [rebuildWitness, ho, ht, heb, hv, hju, hjv, hz, hy, encodeRawBits_eq]
    rfl
  have h3 : inputLabels s = encodeRawLabels (witOrig s) := by
    rw [hl, ho]
    exact (encodeRawLabels_frames labels).symm
  have h4 : inputQueryEnc s = encodeRawBits (inputQuery s) := by
    rw [hqe, hq, encodeRawBits_eq]
  have h5 : (undelimitBlocks (witOrig s)).isSome = true := by
    rw [ho, rawFrames_decode]
    simp
  have h6 : (undelimitBlocks (witTau s)).isSome = true := by
    rw [ht, rawFrames_decode]
    simp
  have h7 : edgeSyntax (inputEdges s) = true := by
    rw [he, hpeRaw]
    exact edgeSyntax_of_forall₂ hpeDecode
  exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩

private theorem raw_sizeShapeChecks {n : ℕ} (x pn pe : Bits) (es : List (ℕ × ℕ))
    (labels : List Bits) (query : Bits) (tau : Fin n → Bits) (edgeBounds : Bits)
    (q : List (Fin n))
    (hx : x = delimit pn ++ (delimit pe ++ (delimit (bitEncode labels) ++ bitEncode query)))
    (hn : Computability.decodeNat pn = n) (hlen : labels.length = n)
    (hshape : ∀ v : Fin n, labels[v.val].length = (tau v).length) :
    let c := rawCertificate labels tau edgeBounds es q
    sizeShapeChecks (bitEncode (x, bitEncode c)) = true := by
  dsimp only
  let c := rawCertificate labels tau edgeBounds es q
  let s := bitEncode (x, bitEncode c)
  change sizeShapeChecks s = true
  have hi := inputFields_raw x (bitEncode c) pn pe labels query hx
  have hw := witnessFields_encode x c
  rcases hi with ⟨hpn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  change inputNat s = pn at hpn
  change witOrig s = rawFrames labels at ho
  change witTau s = rawFrames (List.ofFn tau) at ht
  simp only [sizeShapeChecks, Bool.and_eq_true, rawEq_iff]
  constructor
  · rw [hpn, ho]
    change countGuard (pn, (labels.map delimit).flatten) = true
    rw [countGuard_spec]
    simpa [hn] using hlen
  · rw [ho, ht]
    rw [rawFrames, rawFrames, rawLabelShape_frames, rawLabelShape_frames]
    apply congrArg (fun xs : List Bits => (xs.map delimit).flatten)
    apply List.ext_getElem
    · simp [hlen]
    · intro k hk hk'
      simp only [List.getElem_map, List.getElem_ofFn]
      have hs := hshape ⟨k, by simpa [hlen] using hk⟩
      simpa using congrArg (fun m => List.replicate m false) hs

private theorem raw_spellingCheck {n : ℕ} (s : Bits) (query : Bits)
    (tau : Fin n → Bits) (q : List (Fin n))
    (hv : witVertices s = bitEncode (vertexConstraints tau q))
    (hq : inputQuery s = query) (hspell : (q.map tau).flatten = query) :
    spellingCheck s = true := by
  simp only [spellingCheck, vertexCodes, hv, hq, Bool.and_eq_true, rawEq_iff]
  rw [vertexCodes_encode]
  constructor
  · have hc := labelCodes_canonical (q.map tau)
    rw [List.map_map] at hc
    have hm : q.map (labelCode ∘ tau) = q.map (fun v => labelCode (tau v)) := by
      apply List.map_congr_left
      intro v hv
      rfl
    rw [hm] at hc
    exact hc
  · have hd := dropLabelCodes (q.map tau)
    rw [List.map_map, hspell] at hd
    have hm : q.map (labelCode ∘ tau) = q.map (fun v => labelCode (tau v)) := by
      apply List.map_congr_left
      intro v hv
      rfl
    rw [hm] at hd
    exact hd

private theorem raw_continuityCheck {n : ℕ} (s : Bits) (es : List (ℕ × ℕ))
    (tau : Fin n → Bits) (q : List (Fin n))
    (hv : witVertices s = bitEncode (vertexConstraints tau q))
    (hju : witJointU s = bitEncode (jointConstraints false es q))
    (hjv : witJointV s = bitEncode (jointConstraints true es q))
    (hz : witLast s = lastVertex q) (hy : witFirst s = firstVertex q)
    (hqne : q ≠ []) : continuityCheck s = true := by
  simp only [continuityCheck, jointValues, hv, hju, hjv, hz, hy,
    Bool.and_eq_true, rawEq_iff]
  change
    (edgeProjection false (recordRelations (bitEncode (jointConstraints false es q))) ++
      delimit (lastVertex q) = recordField 0 (bitEncode (vertexConstraints tau q))) ∧
    (delimit (firstVertex q) ++
      edgeProjection false (recordRelations (bitEncode (jointConstraints true es q))) =
        recordField 0 (bitEncode (vertexConstraints tau q)))
  rw [jointValues_encode, jointValues_encode, recordVertices_encode]
  cases q with
  | nil => exact (hqne rfl).elim
  | cons a xs =>
      have hlast : lastVertex (a :: xs) =
          Computability.encodeNat ((a :: xs).getLast (by simp)).val := by
        unfold lastVertex
        rw [List.getLast?_eq_some_getLast (by simp)]
        rfl
      have hfirst : firstVertex (a :: xs) = Computability.encodeNat a.val := by
        simp [firstVertex]
      rw [hlast, hfirst]
      constructor
      · change bitEncode ((adjacentPairs (a :: xs)).map fun p => p.1.val) ++
          delimit (Computability.encodeNat ((a :: xs).getLast (by simp)).val) =
            bitEncode ((a :: xs).map Fin.val)
        rw [← bitEncode_singleton_nat, ← bitEncode_list_append]
        apply congrArg bitEncode
        have hh := congrArg (List.map Fin.val) (adjacentPairs_left a xs)
        simp only [List.map_append, List.map_map, List.map_singleton] at hh
        change ((adjacentPairs (a :: xs)).map fun p => p.1.val) ++
          [((a :: xs).getLast (by simp)).val] = (a :: xs).map Fin.val at hh
        exact hh
      · change delimit (Computability.encodeNat a.val) ++
          bitEncode ((adjacentPairs (a :: xs)).map fun p => p.2.val) =
            bitEncode ((a :: xs).map Fin.val)
        rw [← bitEncode_singleton_nat, ← bitEncode_list_append]
        apply congrArg bitEncode
        have hh := congrArg (List.map Fin.val) (adjacentPairs_right a xs)
        simp only [List.map_append, List.map_map, List.map_singleton] at hh
        change [a.val] ++ ((adjacentPairs (a :: xs)).map fun p => p.2.val) =
          (a :: xs).map Fin.val at hh
        exact hh

private theorem raw_pathCheck {n : ℕ} (s : Bits) (es : List (ℕ × ℕ))
    (query : Bits) (tau : Fin n → Bits) (q : List (Fin n))
    (hv : witVertices s = bitEncode (vertexConstraints tau q))
    (hju : witJointU s = bitEncode (jointConstraints false es q))
    (hjv : witJointV s = bitEncode (jointConstraints true es q))
    (hz : witLast s = lastVertex q) (hy : witFirst s = firstVertex q)
    (hq : inputQuery s = query) (hspell : (q.map tau).flatten = query) :
    pathCheck s = true := by
  cases q with
  | nil =>
      have hquery : query = [] := by simpa using hspell.symm
      rw [hquery] at hq
      simp only [pathCheck, emptyPathCheck]
      rw [hv, hju, hjv, hq]
      simp [vertexConstraints, jointConstraints, adjacentPairs]
      apply Or.inl
      rw [bitEncode_list_frames]
      rfl
  | cons a xs =>
      have hs := raw_spellingCheck s query tau (a :: xs) hv hq hspell
      have hc := raw_continuityCheck s es tau (a :: xs) hv hju hjv hz hy (by simp)
      simp [pathCheck, nonemptyPathCheck, hs, hc]

private theorem raw_verifyRaw {n : ℕ} (x pn pe : Bits) (edgePs : List Bits)
    (es : List (ℕ × ℕ)) (labels : List Bits) (query : Bits) (tau : Fin n → Bits)
    (q : List (Fin n))
    (hx : x = delimit pn ++ (delimit pe ++ (delimit (bitEncode labels) ++ bitEncode query)))
    (hpeRaw : pe = rawFrames edgePs)
    (hpeDecode : List.Forall₂ (fun p e => bitDecode p = some e) edgePs es)
    (hn : Computability.decodeNat pn = n) (hlen : labels.length = n)
    (hbound : ∀ e ∈ es, e.1 < labels.length ∧ e.2 < labels.length)
    (hshape : ∀ v : Fin n, labels[v.val].length = (tau v).length)
    (hchain : q.IsChain (fun a b => (a.val, b.val) ∈ es))
    (hspell : (q.map tau).flatten = query) :
    let edgeBounds := rawEdgeBoundConstraints edgePs
    let c := rawCertificate labels tau edgeBounds es q
    verifyRaw (bitEncode (x, bitEncode c)) = true := by
  dsimp only
  let edgeBounds := rawEdgeBoundConstraints edgePs
  let c := rawCertificate labels tau edgeBounds es q
  let s := bitEncode (x, bitEncode c)
  change verifyRaw s = true
  have hi := inputFields_raw x (bitEncode c) pn pe labels query hx
  have hw := witnessFields_encode x c
  rcases hi with ⟨hpn, he, hl, hqe, hq⟩
  rcases hw with ⟨ho, ht, heb, hv, hju, hjv, hz, hy⟩
  change inputNat s = pn at hpn
  change inputEdges s = pe at he
  change inputLabels s = bitEncode labels at hl
  change inputQueryEnc s = bitEncode query at hqe
  change inputQuery s = query at hq
  change witOrig s = rawFrames labels at ho
  change witTau s = rawFrames (List.ofFn tau) at ht
  change witEdgeBounds s = edgeBounds at heb
  change witVertices s = bitEncode (vertexConstraints tau q) at hv
  change witJointU s = bitEncode (jointConstraints false es q) at hju
  change witJointV s = bitEncode (jointConstraints true es q) at hjv
  change witLast s = lastVertex q at hz
  change witFirst s = firstVertex q at hy
  have hspec := rawEdgeBoundConstraints_spec hpeDecode
  change bitDecode edgeBounds = some (edgeBoundConstraints es) ∧
      constraintEdges edgeBounds = rawFrames edgePs ∧
      recordField 0 edgeBounds = edgeProjection false (rawFrames edgePs) ∧
      recordField 1 edgeBounds = edgeProjection true (rawFrames edgePs) at hspec
  have hsy := raw_syntaxChecks x pn pe edgePs es labels query tau edgeBounds q hx hpeRaw hpeDecode
  have hsz := raw_sizeShapeChecks x pn pe es labels query tau edgeBounds q hx hn hlen hshape
  dsimp only at hsy hsz
  change syntaxChecks s = true at hsy
  change sizeShapeChecks s = true at hsz
  have hbc : edgeBoundCsp s = true := by
    simp only [edgeBoundCsp, zeroDomains, zeroAssignment, ho, heb]
    exact edgeBoundCsp_raw labels es edgeBounds hspec.1 hbound
  have hert : edgeRoundTripCheck s = true := by
    simp only [edgeRoundTripCheck, rawEq_iff, he, heb, hpeRaw]
    exact hspec.2.1.symm
  have hep : edgeProjectionCheck s = true := by
    simp only [edgeProjectionCheck, Bool.and_eq_true, rawEq_iff, heb, he, hpeRaw]
    exact ⟨hspec.2.2.1, hspec.2.2.2⟩
  have hlc : labelCsp s = true := by
    simp only [labelCsp, labelDomains, labelAssignment, ht, hv]
    exact labelCsp_raw tau q
  have hpeDecode' : bitDecode (rawFrames edgePs) = some es :=
    bitDecode_rawFrames_of_forall₂ hpeDecode
  have he0 : endpointCsp false s = true := by
    simp only [endpointCsp, endpointDomains, endpointAssignment, he, hju,
      Bool.false_eq_true, ↓reduceIte, hpeRaw]
    exact endpointCsp_raw false (rawFrames edgePs) es q hpeDecode' hchain
  have he1 : endpointCsp true s = true := by
    simp only [endpointCsp, endpointDomains, endpointAssignment, he, hjv,
      ↓reduceIte, hpeRaw]
    exact endpointCsp_raw true (rawFrames edgePs) es q hpeDecode' hchain
  have hj : jointIndexCheck s = true := by
    simp only [jointIndexCheck, rawEq_iff, hju, hjv]
    change recordField 0 (bitEncode (jointConstraints false es q)) =
      recordField 0 (bitEncode (jointConstraints true es q))
    rw [recordField_encode, recordField_encode]
    simp only [jointConstraints, List.map_map]
    apply congrArg bitEncode
    apply List.map_congr_left
    intro p hp
    simp
  have hr : relationChecks s = true := by
    simp only [relationChecks, Bool.and_eq_true, hv, hju, hjv]
    rw [relationCountCheck_encode, relationCountCheck_encode, relationCountCheck_encode]
    refine ⟨⟨relationCount_of_singletons _ ?_, relationCount_of_singletons _ ?_⟩,
      relationCount_of_singletons _ ?_⟩
    · intro d hd
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
      rfl
    · intro d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      rfl
    · intro d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      rfl
  have hp := raw_pathCheck s es query tau q hv hju hjv hz hy hq hspell
  simp [verifyRaw, hsy, hsz, hbc, hert, hep, hlc, he0, he1, hj, hr, hp]

private theorem rawFrames_length_le_of_each (xs : List Bits) (count M : ℕ)
    (hcount : xs.length ≤ count) (heach : ∀ x ∈ xs, (delimit x).length ≤ M) :
    (rawFrames xs).length ≤ count * M := by
  have h : (rawFrames xs).length ≤ xs.length * M := by
    clear hcount
    unfold rawFrames
    induction xs with
    | nil => simp
    | cons x xs ih =>
        have hx := heach x (by simp)
        have ht := ih (fun y hy => heach y (by simp [hy]))
        change (delimit x ++ (xs.map delimit).flatten).length ≤ (xs.length + 1) * M
        simp only [List.length_append]
        rw [Nat.add_mul, Nat.one_mul]
        omega
  exact h.trans (Nat.mul_le_mul_right _ hcount)

private theorem rawEdgeConstraintPayload_delimit_length_le {p : Bits} {e : ℕ × ℕ}
    (hdecode : bitDecode p = some e) (N : ℕ) (hp : p.length ≤ N) :
    (delimit (rawEdgeConstraintPayload p)).length ≤ 20 * (N + 1) + 11 := by
  rcases rawEdgeConstraintPayload_of_decode hdecode with ⟨u, v, hpraw, hu, hv, hcraw⟩
  have huLen : u.length ≤ N := by
    rw [hpraw, List.length_append, length_delimit] at hp
    omega
  have hvLen : v.length ≤ N := by
    rw [hpraw, List.length_append, length_delimit] at hp
    omega
  have hN : 1 ≤ N := by
    rw [hpraw, List.length_append, length_delimit] at hp
    omega
  rw [hcraw, length_delimit, List.length_append, List.length_append,
    length_delimit, length_delimit]
  have hz : (bitEncode ([(0, 0)] : List (ℕ × ℕ))).length ≤ 19 := by
    change (delimit (delimit (Computability.encodeNat 0) ++ Computability.encodeNat 0)).length ≤ 19
    simp [length_delimit]
  omega

private theorem forall₂_exists_of_mem_left {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons hab htail ih =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, by simp, hab⟩
      · obtain ⟨y, hy, hxy⟩ := ih hx
        exact ⟨y, by simp [hy], hxy⟩

private theorem firstVertex_length_le {n : ℕ} (q : List (Fin n)) :
    (firstVertex q).length ≤ n := by
  cases q with
  | nil => simp [firstVertex]
  | cons a q =>
      simp only [firstVertex, List.head?_cons, Option.map_some, Option.getD_some]
      exact (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le a.val).trans (Nat.le_of_lt a.isLt)

private theorem lastVertex_length_le {n : ℕ} (q : List (Fin n)) :
    (lastVertex q).length ≤ n := by
  cases q with
  | nil => simp [lastVertex]
  | cons a q =>
      have hne : a :: q ≠ [] := by simp
      rw [lastVertex, List.getLast?_eq_some_getLast hne]
      simp only [Option.map_some, Option.getD_some]
      exact (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le ((a :: q).getLast hne).val).trans
        (Nat.le_of_lt ((a :: q).getLast hne).isLt)

private theorem exists_bounded_verifier_of_compatible {x : Bits}
    {i : Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool}
    (hd : bitDecode x = some i)
    (hi : Domains.Biology.ComputationalBiology.StringToGraphMatching.IsCompatibleInstance i) :
    ∃ w, binaryCompatibilityVerifier (x, w) = true ∧ w.length ≤ certificateBound x.length := by
  rcases i with ⟨n, es, labels, query⟩
  change bitDecode x = some (n, es, labels, query) at hd
  open Domains.Biology.ComputationalBiology.StringToGraphMatching in
    rcases hi with ⟨hwell, p, hp, tau, htau, hspell⟩
  change labels.length = n ∧
    (∀ e ∈ es, e.1 < n ∧ e.2 < n) at hwell
  change p.IsChain (fun a b => (a.val, b.val) ∈ es) at hp
  change ∀ v, (tau v).length =
    (Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceLabel
      (n, es, labels, query) v).length at htau
  change (p.map tau).flatten = query at hspell
  obtain ⟨q, hchain, hqspell, hqlen⟩ :=
    BoundedCompatiblePath.bounded_path_bool
      (R := fun a b : Fin n => (a.val, b.val) ∈ es) tau query hp hspell
  obtain ⟨pn, r1, hx1, hpn, hr1⟩ := decoded_pair_parts hd
  have hpn' : Computability.decodeNat pn = n := by
    change some (Computability.decodeNat pn) = some n at hpn
    exact Option.some.inj hpn
  obtain ⟨pe, r2, hr1raw, hpe, hr2⟩ := decoded_pair_parts hr1
  obtain ⟨pl, pq, hr2raw, hlabels, hquery⟩ := decoded_pair_parts hr2
  have hlabelsRaw := decoded_labels_eq_encode hlabels
  have hqueryRaw := decoded_bool_list_eq_encode hquery
  have hx : x = delimit pn ++
      (delimit pe ++ (delimit (bitEncode labels) ++ bitEncode query)) := by
    rw [hx1, hr1raw, hr2raw, hlabelsRaw, hqueryRaw]
  obtain ⟨edgePs, hpeRaw, hpeDecode⟩ := bitDecode_list_frames hpe
  let edgeBounds := rawEdgeBoundConstraints edgePs
  let c := rawCertificate labels tau edgeBounds es q
  refine ⟨bitEncode c, ?_, ?_⟩
  · change verifyRaw (bitEncode (x, bitEncode c)) = true
    apply raw_verifyRaw x pn pe edgePs es labels query tau q hx hpeRaw hpeDecode hpn' hwell.1
    · intro e he
      simpa [hwell.1] using hwell.2 e he
    · intro v
      have hv : labels[v.val] =
          Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceLabel
            (n, es, labels, query) v := by
        symm
        rw [Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceLabel,
          List.getD_eq_getElem _ _ (by simp [hwell.1])]
      rw [hv, ← htau v]
    · simpa [Domains.Biology.ComputationalBiology.StringToGraphMatching.IsPath,
        Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceGraph] using hchain
    · exact hqspell
  · let N := x.length
    have hb := decoded_instance_bounds hd hwell
    have hnN : n ≤ N := hb.1
    have heN : es.length ≤ N := hb.2.1
    have hqueryN : query.length ≤ N := hb.2.2.1
    have hlabelsN : ∀ l ∈ labels, l.length ≤ N := hb.2.2.2
    have hlabelsCount : labels.length ≤ N := by simpa [hwell.1] using hnN
    have horig : (rawFrames labels).length ≤ N * (2 * N + 1) :=
      rawFrames_length_le labels N hlabelsCount hlabelsN
    have hshape : ∀ v : Fin n, labels[v.val].length = (tau v).length := by
      intro v
      have hv : labels[v.val] =
          Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceLabel
            (n, es, labels, query) v := by
        symm
        rw [Domains.Biology.ComputationalBiology.StringToGraphMatching.instanceLabel,
          List.getD_eq_getElem _ _ (by simp [hwell.1])]
      rw [hv, ← htau v]
    have htauLen : ∀ v : Fin n, (tau v).length ≤ N := by
      intro v
      rw [← hshape v]
      exact hlabelsN labels[v.val] (List.getElem_mem ..)
    have htauEach : ∀ t ∈ List.ofFn tau, t.length ≤ N := by
      intro t ht
      simp only [List.mem_ofFn] at ht
      obtain ⟨v, rfl⟩ := ht
      exact htauLen v
    have htauRaw : (rawFrames (List.ofFn tau)).length ≤ N * (2 * N + 1) := by
      apply rawFrames_length_le (List.ofFn tau) N
      · simpa [hwell.1] using hnN
      · exact htauEach
    have hpeLenX : pe.length ≤ x.length := by
      rw [hx, List.length_append, List.length_append, List.length_append,
        length_delimit, length_delimit, length_delimit]
      omega
    have hpeLen : pe.length ≤ N := by simpa [N] using hpeLenX
    have hedgePsEach : ∀ p ∈ edgePs, p.length ≤ N := by
      intro ep hep
      have hmem : delimit ep ∈ edgePs.map delimit := List.mem_map.mpr ⟨ep, hep, rfl⟩
      have hseg := member_length_le_flatten hmem
      change (delimit ep).length ≤ (rawFrames edgePs).length at hseg
      have hdelim : ep.length ≤ (delimit ep).length := by rw [length_delimit]; omega
      rw [← hpeRaw] at hseg
      exact hdelim.trans (hseg.trans hpeLen)
    have hedgeBounds : edgeBounds.length ≤ N * (20 * (N + 1) + 11) := by
      unfold edgeBounds rawEdgeBoundConstraints
      apply rawFrames_length_le_of_each _ N (20 * (N + 1) + 11)
      · rw [List.length_map, List.Forall₂.length_eq hpeDecode]
        exact heN
      · intro z hz
        obtain ⟨ep, hep, rfl⟩ := List.mem_map.mp hz
        obtain ⟨e, he, hdecode⟩ := forall₂_exists_of_mem_left hpeDecode hep
        exact rawEdgeConstraintPayload_delimit_length_le hdecode N (hedgePsEach ep hep)
    have hqN : q.length ≤ N * (N + 1) :=
      hqlen.trans (Nat.mul_le_mul hnN (Nat.add_le_add_right hqueryN 1))
    have hvertexFields : ∀ d ∈ vertexConstraints tau q,
        (Computability.encodeNat d.1).length ≤ N + 1 ∧
        (Computability.encodeNat d.2.1).length ≤ N + 1 ∧ d.2.2.length = 1 ∧
        ∀ r ∈ d.2.2, (Computability.encodeNat r.1).length ≤ N + 1 ∧
          (Computability.encodeNat r.2).length ≤ N + 1 := by
      intro d hd
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
      have hval := (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le v.val).trans
        ((Nat.le_of_lt v.isLt).trans hnN)
      refine ⟨hval.trans (Nat.le_add_right _ _), hval.trans (Nat.le_add_right _ _), rfl, ?_⟩
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      have hcode : (Computability.encodeNat (labelCode (tau v))).length ≤ N + 1 := by
        rw [labelCode_encode, List.length_append]
        simp only [List.length_singleton]
        have htv := htauLen v
        omega
      exact ⟨hcode, hcode⟩
    have hvertex : (bitEncode (vertexConstraints tau q)).length ≤
        (N * (N + 1)) * (20 * (N + 1) + 11) := by
      apply constraints_encode_length_le _ (N * (N + 1)) (N + 1)
      · simpa [vertexConstraints] using hqN
      · exact hvertexFields
    have hjointFields : ∀ right d, d ∈ jointConstraints right es q →
        (Computability.encodeNat d.1).length ≤ N + 1 ∧
        (Computability.encodeNat d.2.1).length ≤ N + 1 ∧ d.2.2.length = 1 ∧
        ∀ r ∈ d.2.2, (Computability.encodeNat r.1).length ≤ N + 1 ∧
          (Computability.encodeNat r.2).length ≤ N + 1 := by
      intro right d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      have hidx : es.idxOf (p.1.val, p.2.val) ≤ N :=
        (List.idxOf_le_length ..).trans heN
      have hidxEnc := (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le
        (es.idxOf (p.1.val, p.2.val))).trans hidx
      have hu := (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le p.1.val).trans
        ((Nat.le_of_lt p.1.isLt).trans hnN)
      have hv := (Cslib.Complexity.Karp.EmitSS.encodeNat_length_le p.2.val).trans
        ((Nat.le_of_lt p.2.isLt).trans hnN)
      refine ⟨hidxEnc.trans (Nat.le_add_right _ _), hidxEnc.trans (Nat.le_add_right _ _),
        rfl, ?_⟩
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      have hu' := hu.trans (Nat.le_add_right N 1)
      have hv' := hv.trans (Nat.le_add_right N 1)
      cases right
      · simpa using And.intro hu' hu'
      · simpa using And.intro hv' hv'
    have hjoint : ∀ right, (bitEncode (jointConstraints right es q)).length ≤
        (N * (N + 1)) * (20 * (N + 1) + 11) := by
      intro right
      apply constraints_encode_length_le _ (N * (N + 1)) (N + 1)
      · simpa [jointConstraints] using (adjacentPairs_length_le q).trans hqN
      · exact hjointFields right
    have hlast : (lastVertex q).length ≤ N := (lastVertex_length_le q).trans hnN
    have hfirst : (firstVertex q).length ≤ N := (firstVertex_length_le q).trans hnN
    have hjuLen := hjoint false
    have hjvLen := hjoint true
    have hc := verifierCertificate_encode_length_le c
    change (bitEncode c).length ≤ 6 * ((rawFrames labels).length +
      (rawFrames (List.ofFn tau)).length + edgeBounds.length +
      (bitEncode (vertexConstraints tau q)).length +
      (bitEncode (jointConstraints false es q)).length +
      (bitEncode (jointConstraints true es q)).length +
      (lastVertex q).length + (firstVertex q).length) + 7 at hc
    unfold certificateBound
    dsimp only [N] at *
    have hboundForm :
        6 * (2 * x.length * (2 * x.length + 1) +
          x.length * (20 * (x.length + 1) + 11) +
          3 * (x.length * (x.length + 1)) * (20 * (x.length + 1) + 11) +
          2 * x.length) + 7 =
        6 * (2 * (x.length * (2 * x.length + 1)) +
          x.length * (20 * (x.length + 1) + 11) +
          3 * ((x.length * (x.length + 1)) * (20 * (x.length + 1) + 11)) +
          2 * x.length) + 7 := by ring
    rw [hboundForm]
    omega

private theorem binaryCompatibilityDec_iff_verifier (x : Bits) :
    Domains.Biology.ComputationalBiology.StringToGraphMatching.compatibilityDec Bool x = true ↔
      ∃ w, w.length ≤ certificateBound x.length ∧
        binaryCompatibilityVerifier (x, w) = true := by
  cases hd : bitDecode (α :=
      Domains.Biology.ComputationalBiology.StringToGraphMatching.CompatibilityInstance Bool) x with
  | none =>
      constructor
      · simp [Domains.Biology.ComputationalBiology.StringToGraphMatching.compatibilityDec, hd]
      · rintro ⟨w, -, hw⟩
        obtain ⟨i, hi, hcompat⟩ := accepted_isCompatible x w hw
        rw [hd] at hi
        simp at hi
  | some i =>
      simp only [Domains.Biology.ComputationalBiology.StringToGraphMatching.compatibilityDec,
        hd, decide_eq_true_eq]
      constructor
      · intro hi
        obtain ⟨w, hw, hlen⟩ := exists_bounded_verifier_of_compatible hd hi
        exact ⟨w, hlen, hw⟩
      · rintro ⟨w, -, hw⟩
        obtain ⟨j, hj, hcompat⟩ := accepted_isCompatible x w hw
        have hji : j = i := Option.some.inj (hj.symm.trans hd)
        simpa [hji] using hcompat

end Domains.Biology.ComputationalBiology.StringToGraphMatching

namespace WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted

open Domains.Biology.ComputationalBiology.StringToGraphMatching

/-- **Binary compatibility is in NP** (Theorem 2, membership). The decision problem
`compatibilityDec Bool`, which accepts the bitstrings that decode to a well-formed encoded
instance over the binary alphabet `Bool` with a path compatible with its query, belongs to
`Cslib.Complexity.NP`.

Source: R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate
matching", arXiv:2001.01961 (2020), Section 3.2, Theorem 2. -/
public theorem binaryCompatibilityDec_mem_NP :
    compatibilityDec Bool ∈ Cslib.Complexity.NP := by
  refine ⟨certificatePolynomial, binaryCompatibilityVerifier,
    isPolyTime_binaryCompatibilityVerifier, fun x => ?_⟩
  rw [certificatePolynomial_eval]
  exact binaryCompatibilityDec_iff_verifier x

end WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
