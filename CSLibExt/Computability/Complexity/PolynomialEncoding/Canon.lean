/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.ListLoops
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import Mathlib.Tactic.Linarith

/-!
# Canonical re-encoding of decodable bit strings

A bit string that decodes to a value need not be the canonical encoding of that value: the
binary decoder of natural numbers accepts noncanonical payloads. For types built from natural
numbers by products and lists, `CanonPoly T` provides a polynomial-time function sending every
bit string that decodes to `t` to the canonical encoding of `t`, a polynomial-time test of
decodability, and a linear bound on the length of the canonical encoding. Together with a
polynomially realized function on `T`, they decide a predicate of the decoded value on all bit
strings (`isPolyTime_of_canonPoly`).
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability
open Cslib.Complexity.PolynomialEncoding.PolyFun

/-- **Polynomial-time canonical re-encoding.** A type $T$ with a bit string encoding has it when
there are a polynomial-time function sending each bit string that decodes to some $t$ to the
encoding of $t$, a polynomial-time test of whether a bit string decodes, and a constant $K$ with
the encoding of every decoded $t$ at most $K$ times as long as the bit string, plus $K$.

Source: introduced here. -/
def CanonPoly (T : Type) [BitstringEncoding T] : Prop :=
  (∃ canon : List Bool → List Bool, IsPolyTime canon ∧
    ∀ x t, bitDecode (α := T) x = some t → canon x = bitEncode t) ∧
  (∃ dec : List Bool → List Bool, IsPolyTime dec ∧
    ∀ x, dec x = [(bitDecode (α := T) x).isSome]) ∧
  ∃ K : ℕ, ∀ x t, bitDecode (α := T) x = some t → (bitEncode t).length ≤ K * x.length + K

/-! ### Natural numbers -/

theorem bitDecode_nat (x : List Bool) : bitDecode (α := ℕ) x = some (decodeNat x) := rfl

theorem canonPoly_nat : CanonPoly ℕ := by
  refine ⟨⟨FramedCNF.normalizeNat, FramedCNF.NormalizeMachine.isPolyTime_normalizeNat,
    fun x t h => ?_⟩, ⟨fun _ => [true], ?_, fun x => ?_⟩, ⟨2, fun x t h => ?_⟩⟩
  · rw [bitDecode_nat] at h
    cases h
    rw [FramedCNF.normalizeNat_eq_encode_decode]; rfl
  · obtain ⟨r, hr, hre⟩ := PolyFun.const (α := Raw) (⟨[true]⟩ : Raw)
    exact (show r = fun _ => [true] from funext fun x => hre ⟨x⟩) ▸ hr
  · rw [bitDecode_nat]; rfl
  · rw [bitDecode_nat] at h
    cases h
    have := FramedCNF.length_normalizeNat_le x
    rw [FramedCNF.normalizeNat_eq_encode_decode] at this
    change (encodeNat (decodeNat x)).length ≤ _
    omega

/-! ### Frames -/

theorem eq_of_undelimit : ∀ {x p r : List Bool}, undelimit x = some (p, r) → x = delimit p ++ r
  | false :: rest, p, r, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | true :: b :: input, p, r, h => by
    simp only [undelimit, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨⟨p', r'⟩, hq, rfl, rfl⟩ := h
    rw [eq_of_undelimit hq]
    rfl
  | [true], _, _, h => by simp [undelimit] at h
  | [], _, _, h => by simp [undelimit] at h

/- The frame test: a well-formed first frame. -/
def frameStep : Option Bool → Bool → Option Bool × List Bool
  | some false, t => (if t then some true else none, [])
  | some true, _ => (some false, [])
  | none, _ => (none, [])

theorem scan_frame_done (x : List Bool) :
    scan frameStep (fun q => [q = none]) none x = [true] := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [scan, frameStep] using ih

theorem scan_frame : ∀ x : List Bool,
    scan frameStep (fun q => [q = none]) (some false) x = [(undelimit x).isSome]
  | [] => rfl
  | false :: rest => by simp [scan, frameStep, scan_frame_done, undelimit]
  | [true] => by simp [scan, frameStep, undelimit]
  | true :: b :: input => by
    simp only [scan, frameStep, ite_true, List.nil_append, scan_frame input, undelimit,
      Option.isSome_map]

theorem polyFun_frameOk : PolyFun (fun x : Raw => (undelimit x.bits).isSome) :=
  PolyFun.ofScan frameStep (fun q => [q = none]) (some false) fun x => scan_frame x.bits

theorem bitDecode_prod {A B : Type} [BitstringEncoding A] [BitstringEncoding B] (x : List Bool) :
    bitDecode (α := A × B) x = match undelimit x with
      | none => none
      | some (block, rest) => match bitDecode (α := A) block, bitDecode (α := B) rest with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

theorem canonPoly_prod {A B : Type} [BitstringEncoding A] [BitstringEncoding B]
    (hA : CanonPoly A) (hB : CanonPoly B) : CanonPoly (A × B) := by
  obtain ⟨⟨cA, hcA, hcAe⟩, ⟨dA, hdA, hdAe⟩, KA, hKA⟩ := hA
  obtain ⟨⟨cB, hcB, hcBe⟩, ⟨dB, hdB, hdBe⟩, KB, hKB⟩ := hB
  -- decoding a pair
  have hdec : ∀ x : List Bool, ∀ t : A × B, bitDecode x = some t →
      x = delimit (payload x) ++ suffix x ∧ bitDecode (payload x) = some t.1 ∧
        bitDecode (suffix x) = some t.2 := by
    intro x t h
    rw [bitDecode_prod] at h
    split at h
    · cases h
    · rename_i p r hu
      have hx := eq_of_undelimit hu
      rw [hx, payload_delimit_append, suffix_delimit_append]
      refine ⟨rfl, ?_⟩
      split at h
      · rename_i a b ha hb
        cases h
        exact ⟨ha, hb⟩
      · cases h
  refine ⟨⟨fun x => delimit (cA (payload x)) ++ cB (suffix x),
    polyAppend ((isPolyTime_payload.comp hcA).comp polyDelimit) (isPolyTime_suffix.comp hcB),
    fun x t h => ?_⟩, ?_, ⟨2 * KA + KB + 2, fun x t h => ?_⟩⟩
  · obtain ⟨-, h1, h2⟩ := hdec x t h
    change delimit (cA (payload x)) ++ cB (suffix x) = _
    rw [hcAe _ _ h1, hcBe _ _ h2]; rfl
  · -- the decodability test
    have hPA : PolyFun (fun x : Raw => (bitDecode (α := A) (payload x.bits)).isSome) :=
      ⟨fun x => dA (payload x), isPolyTime_payload.comp hdA, fun x => hdAe _⟩
    have hPB : PolyFun (fun x : Raw => (bitDecode (α := B) (suffix x.bits)).isSome) :=
      ⟨fun x => dB (suffix x), isPolyTime_suffix.comp hdB, fun x => hdBe _⟩
    obtain ⟨r, hr, hre⟩ := ite polyFun_frameOk (ite hPA hPB (const false)) (const false)
    refine ⟨r, hr, fun x => ?_⟩
    have := hre ⟨x⟩
    simp only [bitEncode_raw] at this
    rw [this, bitDecode_prod]
    cases hu : undelimit x with
    | none => rfl
    | some q =>
      obtain ⟨p, rr⟩ := q
      have hx := eq_of_undelimit hu
      simp only [Option.isSome_some, ite_true]
      rw [hx, payload_delimit_append, suffix_delimit_append]
      cases bitDecode (α := A) p <;> cases bitDecode (α := B) rr <;> rfl
  · obtain ⟨hx, h1, h2⟩ := hdec x t h
    have e1 := hKA _ _ h1
    have e2 := hKB _ _ h2
    change (delimit (bitEncode t.1) ++ bitEncode t.2).length ≤ _
    rw [List.length_append, length_delimit]
    have hl : x.length = 2 * (payload x).length + 1 + (suffix x).length := by
      conv_lhs => rw [hx]
      rw [List.length_append, length_delimit]
    rw [hl]
    nlinarith

/-! ### Lists -/

theorem eq_of_undelimitBlocksAux : ∀ (fuel : ℕ) {x : List Bool} {bs : List (List Bool)},
    undelimitBlocksAux fuel x = some bs → x = (bs.map delimit).flatten
  | f, [], bs, h => by
    cases f <;> simp only [undelimitBlocksAux, Option.some.injEq, List.nil_eq] at h <;>
      (subst h; rfl)
  | 0, _ :: _, _, h => by simp [undelimitBlocksAux] at h
  | fuel + 1, b :: x, bs, h => by
    simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨p, r⟩, hu, bs', hbs', rfl⟩ := h
    simp only at hbs'
    rw [eq_of_undelimit hu, eq_of_undelimitBlocksAux fuel hbs']
    simp

theorem eq_of_undelimitBlocks {x : List Bool} {bs : List (List Bool)}
    (h : undelimitBlocks x = some bs) : x = (bs.map delimit).flatten :=
  eq_of_undelimitBlocksAux _ h

/- The block test: a concatenation of frames. States: at a frame boundary, inside a frame
expecting a tag, or expecting a payload bit. -/
def blockStep : Bool × Bool → Bool → (Bool × Bool) × List Bool
  | (_, true), _ => ((false, false), [])
  | (_, false), t => (if t then (false, true) else (true, false), [])

theorem scan_block_inside : ∀ (p r : List Bool),
    scan blockStep (fun q => [q = (true, false)]) (false, false) (delimit p ++ r) =
      scan blockStep (fun q => [q = (true, false)]) (true, false) r
  | [], r => rfl
  | b :: p, r => by
    simp only [delimit, List.cons_append, scan, blockStep, ite_true, List.nil_append]
    exact scan_block_inside p r

theorem scan_block_frame (p r : List Bool) :
    scan blockStep (fun q => [q = (true, false)]) (true, false) (delimit p ++ r) =
      scan blockStep (fun q => [q = (true, false)]) (true, false) r := by
  cases p with
  | nil => rfl
  | cons b p =>
    simp only [delimit, List.cons_append, scan, blockStep, ite_true, List.nil_append]
    exact scan_block_inside p r

theorem scan_block_bad_inside : ∀ x : List Bool, undelimit x = none →
    scan blockStep (fun q => [q = (true, false)]) (false, false) x = [false]
  | [], _ => rfl
  | false :: _, h => by simp [undelimit] at h
  | [true], _ => rfl
  | true :: b :: x, h => by
    simp only [undelimit, Option.map_eq_none_iff] at h
    simp only [scan, blockStep, ite_true, List.nil_append]
    exact scan_block_bad_inside x h

theorem scan_block : ∀ (n : ℕ) (x : List Bool), x.length ≤ n →
    scan blockStep (fun q => [q = (true, false)]) (true, false) x = [(undelimitBlocks x).isSome]
  | _, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, b :: x, h => by
    cases hu : undelimit (b :: x) with
    | some q =>
      obtain ⟨p, r⟩ := q
      have hx := eq_of_undelimit hu
      rw [hx, scan_block_frame]
      have hr : r.length ≤ n := by
        have := congrArg List.length hx
        simp only [List.length_append, length_delimit, List.length_cons] at this h
        omega
      rw [scan_block n r hr]
      congr 1
      cases hb : undelimitBlocks r with
      | none =>
        cases hb' : undelimitBlocks (delimit p ++ r) with
        | none => rfl
        | some bs =>
          exfalso
          have := eq_of_undelimitBlocks hb'
          cases bs with
          | nil =>
            have := congrArg List.length this
            simp at this
          | cons p' bs' =>
            simp only [List.map_cons, List.flatten_cons] at this
            have h1 := congrArg undelimit this
            rw [undelimit_delimit, undelimit_delimit] at h1
            simp only [Option.some.injEq, Prod.mk.injEq] at h1
            obtain ⟨-, rfl⟩ := h1
            rw [undelimitBlocks_flatten_delimit] at hb
            cases hb
      | some bs =>
        have := eq_of_undelimitBlocks hb
        rw [this, show delimit p ++ (bs.map delimit).flatten = ((p :: bs).map delimit).flatten
          from rfl, undelimitBlocks_flatten_delimit]
        rfl
    | none =>
      cases b with
      | false => simp [undelimit] at hu
      | true =>
        have hnone : undelimitBlocks (true :: x) = none := by
          cases hb : undelimitBlocks (true :: x) with
          | none => rfl
          | some bs =>
            exfalso
            have := eq_of_undelimitBlocks hb
            cases bs with
            | nil => simp at this
            | cons p bs =>
              rw [List.map_cons, List.flatten_cons] at this
              rw [this, undelimit_delimit] at hu
              cases hu
        rw [hnone]
        cases x with
        | nil => rfl
        | cons c y =>
          simp only [undelimit, Option.map_eq_none_iff] at hu
          simp only [scan, blockStep, ite_true, List.nil_append]
          exact scan_block_bad_inside y hu

theorem polyFun_blocksOk : PolyFun (fun x : Raw => (undelimitBlocks x.bits).isSome) :=
  PolyFun.ofScan blockStep (fun q => [q = (true, false)]) (true, false) fun x =>
    scan_block _ x.bits le_rfl

instance : Inhabited Raw := ⟨⟨[]⟩⟩

theorem length_le_of_mem_flatten {b : List Bool} : ∀ {bs : List (List Bool)}, b ∈ bs →
    2 * b.length + 1 ≤ ((bs.map delimit).flatten).length
  | [], h => by simp at h
  | c :: bs, h => by
    rw [List.map_cons, List.flatten_cons, List.length_append, length_delimit]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := length_le_of_mem_flatten h; omega

theorem bitEncode_list_raw (bs : List (List Bool)) :
    bitEncode (bs.map Raw.mk) = (bs.map delimit).flatten := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, PolyFun.bitEncode_list_cons, ih]
    rfl

theorem mapM_cons_some {A : Type} [BitstringEncoding A] (c : List Bool) (bs : List (List Bool))
    (l : List A) : (c :: bs).mapM bitDecode = some l ↔
      ∃ t l', bitDecode (α := A) c = some t ∧ bs.mapM bitDecode = some l' ∧ l = t :: l' := by
  cases hf : bitDecode (α := A) c <;> cases hm : bs.mapM (bitDecode (α := A)) <;>
    simp [List.mapM_cons, hf, hm, eq_comm]

theorem mapM_some {A : Type} [BitstringEncoding A] : ∀ {bs : List (List Bool)} {l : List A},
    bs.mapM bitDecode = some l →
      ∀ b ∈ bs, ∃ t, bitDecode (α := A) b = some t ∧ bitEncode t ∈ l.map bitEncode
  | [], _, _, b, hb => by simp at hb
  | c :: bs, l, h, b, hb => by
    obtain ⟨t, l', ht, hl', rfl⟩ := (mapM_cons_some c bs l).1 h
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨t, ht, by simp⟩
    · obtain ⟨t', ht', hm⟩ := mapM_some hl' b hb
      exact ⟨t', ht', by simp only [List.map_cons, List.mem_cons]; exact Or.inr hm⟩

theorem mapM_canon {A : Type} [BitstringEncoding A] (cA : List Bool → List Bool)
    (hcA : ∀ x t, bitDecode (α := A) x = some t → cA x = bitEncode t) :
    ∀ {bs : List (List Bool)} {l : List A}, bs.mapM bitDecode = some l →
      (bs.map fun b => delimit (cA b)).flatten = bitEncode l
  | [], _, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | c :: bs, l, h => by
    obtain ⟨t, l', ht, hl', rfl⟩ := (mapM_cons_some c bs l).1 h
    simp only [List.map_cons, List.flatten_cons]
    rw [hcA _ _ ht, mapM_canon cA hcA hl']
    rfl

theorem mapM_isSome {A : Type} [BitstringEncoding A] : ∀ (bs : List (List Bool)) (s : Bool),
    (bs.map Raw.mk).foldl (fun s x => s && (bitDecode (α := A) x.bits).isSome) s =
      (s && (bs.mapM (bitDecode (α := A))).isSome)
  | [], s => by simp
  | c :: bs, s => by
    rw [List.map_cons, List.foldl_cons, mapM_isSome bs]
    cases hc : bitDecode (α := A) c <;> cases hm : bs.mapM (bitDecode (α := A)) <;>
      simp [List.mapM_cons, hc, hm]

theorem length_mapM_le {A : Type} [BitstringEncoding A] (K : ℕ)
    (hK : ∀ x t, bitDecode (α := A) x = some t → (bitEncode t).length ≤ K * x.length + K) :
    ∀ {bs : List (List Bool)} {l : List A}, bs.mapM bitDecode = some l →
      (bitEncode l).length ≤ (2 * K + 1) * ((bs.map delimit).flatten).length
  | [], _, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h
    rw [PolyFun.bitEncode_list_nil]; simp
  | c :: bs, l, h => by
    obtain ⟨t, l', ht, hl', rfl⟩ := (mapM_cons_some c bs l).1 h
    rw [PolyFun.length_bitEncode_list_cons, List.map_cons, List.flatten_cons, List.length_append,
      length_delimit]
    have h1 := hK _ _ ht
    have h2 := length_mapM_le K hK hl'
    nlinarith

theorem bitDecode_list {A : Type} [BitstringEncoding A] (x : List Bool) :
    bitDecode (α := List A) x = (undelimitBlocks x).bind (·.mapM bitDecode) := rfl

/- One step of re-encoding a list block by block. -/
def canonStep (cA : List Bool → List Bool) (q : (Raw × Raw) × Raw) : Raw :=
  ⟨q.1.2.bits ++ delimit (cA q.2.bits)⟩

theorem foldl_canonStep (cA : List Bool → List Bool) (t : Raw) : ∀ (bs : List Raw) (acc : Raw),
    bs.foldl (fun s x => canonStep cA ((t, s), x)) acc =
      ⟨acc.bits ++ (bs.map fun b => delimit (cA b.bits)).flatten⟩
  | [], acc => by simp
  | b :: bs, acc => by
    rw [List.foldl_cons, foldl_canonStep cA t bs]
    simp [canonStep]

theorem canonPoly_list {A : Type} [BitstringEncoding A] (hA : CanonPoly A) :
    CanonPoly (List A) := by
  obtain ⟨⟨cA, hcA, hcAe⟩, ⟨dA, hdA, hdAe⟩, KA, hKA⟩ := hA
  -- canonical re-encoding, block by block, through a clamped fold
  have hstep : PolyFun (canonStep cA) := by
    refine ⟨fun y => suffix (payload y) ++ delimit (cA (suffix y)),
      polyAppend (isPolyTime_payload.comp isPolyTime_suffix)
        ((isPolyTime_suffix.comp hcA).comp polyDelimit), fun q => ?_⟩
    change suffix (payload (delimit (delimit q.1.1.bits ++ q.1.2.bits) ++ q.2.bits)) ++
      delimit (cA (suffix (delimit (delimit q.1.1.bits ++ q.1.2.bits) ++ q.2.bits))) = _
    rw [payload_delimit_append, suffix_delimit_append, suffix_delimit_append]
    rfl
  have hfold := foldlClamp (δ := Raw) (β := Raw) (γ := Raw) (2 * KA + 1) hstep
  let padF : List Raw → Raw := fun bs => ⟨(List.replicate (2 * KA) (bitEncode bs)).flatten⟩
  have hpad : PolyFun padF := ⟨_, isPolyTime_copies (2 * KA), fun _ => rfl⟩
  have hinit : PolyFun (fun bs : List Raw => (padF bs, (⟨[]⟩ : Raw), bs)) :=
    pair hpad (pair (const _) id')
  obtain ⟨rC, hrC, hrCe⟩ := hinit.comp hfold
  -- decodability, block by block
  have hdstep : PolyFun (fun q : Bool × Raw => q.1 && (bitDecode (α := A) q.2.bits).isSome) := by
    have h0 : PolyFun (fun x : Raw => (bitDecode (α := A) x.bits).isSome) :=
      ⟨dA, hdA, fun x => hdAe x.bits⟩
    have h1 : PolyFun (fun q : Bool × Raw => (bitDecode (α := A) q.2.bits).isSome) :=
      snd.comp h0
    exact (ite fst h1 (const false)).congr fun q => by cases q.1 <;> rfl
  have hb1 : ∀ b : Bool, (bitEncode b).length = 1 := fun b => rfl
  have hall := (pair (const true) id').comp (foldl hdstep 0 fun s x => by
    rw [hb1, hb1]; omega)
  obtain ⟨rD, hrD, hrDe⟩ := hall
  refine ⟨⟨rC, hrC, fun x l h => ?_⟩, ?_, ⟨2 * KA + 1, fun x l h => ?_⟩⟩
  · rw [bitDecode_list, Option.bind_eq_some_iff] at h
    obtain ⟨bs, hbs, hl⟩ := h
    have hx := eq_of_undelimitBlocks hbs
    rw [hx, ← bitEncode_list_raw, hrCe]
    simp only
    rw [foldl_clampStep]
    · rw [foldl_canonStep]
      change ([] ++ ((bs.map Raw.mk).map fun b => delimit (cA b.bits)).flatten) = _
      rw [List.nil_append, List.map_map]
      exact mapM_canon cA hcAe hl
    · intro k b hb s' _ _
      simp only [canonStep, bitEncode_raw, List.length_append, length_delimit]
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
      obtain ⟨t, ht, -⟩ := mapM_some hl b0 hb0
      rw [hcAe _ _ ht]
      have h1 := hKA _ _ ht
      have h2 : b0.length ≤ (bitEncode (bs.map Raw.mk)).length := by
        rw [bitEncode_list_raw]
        have := length_le_of_mem_flatten hb0
        omega
      simp only [padF, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
      nlinarith
  · have hAll : PolyFun (fun x : Raw => (⟨rD x.bits⟩ : Raw)) := ⟨rD, hrD, fun _ => rfl⟩
    obtain ⟨d, hd, hde⟩ := ite polyFun_blocksOk hAll (const (⟨[false]⟩ : Raw))
    refine ⟨d, hd, fun x => ?_⟩
    have := hde ⟨x⟩
    simp only [bitEncode_raw] at this
    rw [this, bitDecode_list]
    cases hb : undelimitBlocks x with
    | none => rfl
    | some bs =>
      simp only [Option.isSome_some, ite_true, Option.bind_some]
      rw [eq_of_undelimitBlocks hb, ← bitEncode_list_raw, hrDe]
      change [List.foldl (fun s x => s && (bitDecode (α := A) x.bits).isSome) true
        (bs.map Raw.mk)] = _
      rw [mapM_isSome, Bool.true_and]
  · rw [bitDecode_list, Option.bind_eq_some_iff] at h
    obtain ⟨bs, hbs, hl⟩ := h
    rw [eq_of_undelimitBlocks hbs]
    have := length_mapM_le KA hKA hl
    omega

/-! ### Deciding a predicate of the decoded value -/

/-- **Deciding a predicate of the decoded value.** If $T$ has polynomial-time canonical re-encoding
and $D : T \to \mathrm{Bool}$ is polynomially realized, then the decision problem accepting a bit
string exactly when it decodes to some $t$ with $D(t)$ is polynomial-time.

Source: derived here. -/
theorem isPolyTime_of_canonPoly {T : Type} [BitstringEncoding T] (hT : CanonPoly T)
    {D : T → Bool} (hD : PolyFun D) :
    IsPolyTime (fun x : List Bool => match bitDecode (α := T) x with
      | some t => D t
      | none => false) := by
  obtain ⟨⟨canon, hcanon, hcanone⟩, ⟨dec, hdec, hdece⟩, -⟩ := hT
  obtain ⟨rD, hrD, hrDe⟩ := hD
  have hdecP : PolyFun (fun x : Raw => (bitDecode (α := T) x.bits).isSome) :=
    ⟨dec, hdec, fun x => hdece x.bits⟩
  have hbr : PolyFun (fun x : Raw => (⟨rD (canon x.bits)⟩ : Raw)) :=
    ⟨fun x => rD (canon x), hcanon.comp hrD, fun _ => rfl⟩
  obtain ⟨R, hR, hRe⟩ := ite hdecP hbr (const (⟨[false]⟩ : Raw))
  refine polyEncoded (f := fun x => R (unframeBits x)) ((polyBlocks _ _ _).comp hR) fun x => ?_
  show R (unframeBits (bitEncode x)) = _
  rw [unframeBits_encode]
  have := hRe ⟨x⟩
  simp only [bitEncode_raw] at this
  rw [this]
  cases h : bitDecode (α := T) x with
  | none => rfl
  | some t =>
    simp only [Option.isSome_some, ite_true]
    rw [hcanone x t h, hrDe]

end Cslib.Complexity.PolynomialEncoding
