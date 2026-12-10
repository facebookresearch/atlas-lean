/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Combinators
public import CSLibExt.Computability.Complexity.PolynomialEncoding.BoundedIterate
public import MathlibExt.Computability.BinaryNatEncoding
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import Mathlib.Tactic.Ring

/-!
# Polynomial-time decoding and typed combinators

A polynomial-time function `f : α → β` is only required to behave on encodings of elements of
`α`. When `α` has polynomial-time decoding (`PolyDecode α`: recognizing the bit strings that
decode and decoding them, with a default on failure, are polynomial-time), every such `f` is the
restriction of a polynomial-time map on all bit strings, so the usual closure properties hold on
`α` itself:

* `isPolyTime_fun_pair`: $a \mapsto (f(a), g(a))$;
* `isPolyTime_fun_combine`, `isPolyTime_fun_ite`: Boolean combinations and conditionals;
* `PolyDecode.length_bound`: encodings of values have polynomially bounded length.

Instances: `Unit` (encoded as the empty string), `Bool`, `ℕ` (binary, with the non-canonical
strings normalized by a finite-state scan), products and lists. Lists are decoded block by block
with a bounded iteration (`isPolyTime_iterate_start`).
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse StreamScan MetaMathlibExt.BinaryNatEncoding

/-! ### Small closure lemmas -/

theorem isPolyTime_congr {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {f g : α → β} (hf : IsPolyTime f) (h : ∀ a, f a = g a) : IsPolyTime g := by
  rwa [show g = f from (funext h).symm]

theorem isPolyTime_bits_id : IsPolyTime fun s : List Bool => s := polyDecode polyEncode

theorem isPolyTime_fun_id {α : Type} [BitstringEncoding α] : IsPolyTime fun a : α => a :=
  polyEncoded isPolyTime_bits_id (fun _ => rfl)

theorem isPolyTime_fun_const {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (y : β) :
    IsPolyTime fun _ : α => y :=
  polyEncoded (polyConst (bitEncode y)) (fun _ => rfl)

theorem isPolyTime_fun_fst {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime fun q : α × β => q.1 := isPolyTime_prod_fst

theorem isPolyTime_fun_snd {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    IsPolyTime fun q : α × β => q.2 := isPolyTime_prod_snd

theorem isPolyTime_isEmpty_bits : IsPolyTime fun s : List Bool => s.isEmpty :=
  isPolyTime_congr (isPolyTime_length_le isPolyTime_bits_id (isPolyTime_fun_const []))
    (fun s => by cases s <;> simp)

/-! ### Polynomial-time decoding -/

/-- **Decoding with a default.** `decodeD s` is the element that `s` decodes to, and the default
element of `α` if `s` does not decode: `(bitDecode s).getD default`. -/
def decodeD {α : Type} [BitstringEncoding α] [Inhabited α] (s : List Bool) : α :=
  (bitDecode s).getD default

@[simp]
theorem decodeD_bitEncode {α : Type} [BitstringEncoding α] [Inhabited α] (a : α) :
    decodeD (bitEncode a) = a := by
  simp [decodeD]

/-- **Polynomial-time decoding.** A type $\alpha$ with a bitstring encoding and a default element
has polynomial-time decoding when the map $s \mapsto [\mathrm{decode}(s) \ne \mathrm{none}]$ and
the map `decodeD` (decoding, with the default element on failure) are polynomial-time on all bit
strings. -/
class PolyDecode (α : Type) [BitstringEncoding α] [Inhabited α] : Prop where
  /-- Recognizing the bit strings that decode is polynomial-time. -/
  isPolyTime_isSome : IsPolyTime fun s : List Bool => (bitDecode (α := α) s).isSome
  /-- Decoding with a default is polynomial-time. -/
  isPolyTime_decodeD : IsPolyTime (decodeD (α := α))

section typed

variable {α β γ : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
  [BitstringEncoding β] [BitstringEncoding γ]

/-- A polynomial-time function on a type with polynomial-time decoding is the restriction of a
polynomial-time map on all bit strings. -/
theorem PolyDecode.isPolyTime_raw {f : α → β} (hf : IsPolyTime f) :
    IsPolyTime fun s => bitEncode (f (decodeD s)) :=
  (PolyDecode.isPolyTime_decodeD.comp hf).comp polyEncode

theorem PolyDecode.length_bound {f : α → β} (hf : IsPolyTime f) :
    ∃ q : Polynomial ℕ, ∀ a, (bitEncode (f a)).length ≤ q.eval (bitEncode a).length := by
  obtain ⟨q, hq⟩ := (PolyDecode.isPolyTime_raw hf).length_bound
  exact ⟨q, fun a => by simpa using hq (bitEncode a)⟩

/-- **Pairing.** On a type with polynomial-time decoding, $a \mapsto (f(a), g(a))$ is
polynomial-time when $f$ and $g$ are. -/
theorem isPolyTime_fun_pair {f : α → β} {g : α → γ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => (f a, g a) :=
  polyFromRaw (isPolyTime_pair (PolyDecode.isPolyTime_decodeD.comp hf)
    (PolyDecode.isPolyTime_decodeD.comp hg)) (fun a => by simp)

theorem isPolyTime_fun_combine (op : Bool → Bool → Bool) {p q : α → Bool} (hp : IsPolyTime p)
    (hq : IsPolyTime q) : IsPolyTime fun a => op (p a) (q a) :=
  polyFromRaw (IsPolyTime.combine op (PolyDecode.isPolyTime_decodeD.comp hp)
    (PolyDecode.isPolyTime_decodeD.comp hq)) (fun a => by simp)

theorem isPolyTime_fun_and {p q : α → Bool} (hp : IsPolyTime p) (hq : IsPolyTime q) :
    IsPolyTime fun a => p a && q a :=
  isPolyTime_fun_combine (· && ·) hp hq

theorem isPolyTime_fun_not {p : α → Bool} (hp : IsPolyTime p) : IsPolyTime fun a => !p a :=
  isPolyTime_fun_combine (fun x _ => !x) hp hp

/-- **Conditionals.** On a type with polynomial-time decoding, `if c a then f a else g a` is
polynomial-time when `c`, `f` and `g` are. -/
theorem isPolyTime_fun_ite {c : α → Bool} {f g : α → β} (hc : IsPolyTime c) (hf : IsPolyTime f)
    (hg : IsPolyTime g) : IsPolyTime fun a => if c a then f a else g a := by
  have hc' := PolyDecode.isPolyTime_decodeD.comp hc
  refine polyEncoded (polyAppend (isPolyTime_ite_nil hc' (PolyDecode.isPolyTime_raw hf))
    (isPolyTime_ite_nil (isPolyTime_not hc') (PolyDecode.isPolyTime_raw hg))) (fun a => ?_)
  cases h : c a <;> simp [h]

end typed

/-! ### `Unit` -/

/-- `Unit` is encoded as the empty bit string; only the empty bit string decodes. -/
instance : BitstringEncoding Unit where
  encode _ := []
  decode l := if l = [] then some () else none
  decode_encode _ := rfl

theorem bitEncode_unit (u : Unit) : bitEncode u = [] := rfl

theorem bitDecode_unit (s : List Bool) :
    bitDecode (α := Unit) s = if s = [] then some () else none := rfl

instance : PolyDecode Unit where
  isPolyTime_isSome := isPolyTime_congr isPolyTime_isEmpty_bits
    (fun s => by cases s <;> simp [bitDecode_unit])
  isPolyTime_decodeD := isPolyTime_fun_const ()

/-! ### `Bool` -/

theorem bitDecode_bool (s : List Bool) :
    bitDecode (α := Bool) s = match s with
      | [b] => some b
      | _ => none := rfl

instance : PolyDecode Bool where
  isPolyTime_isSome := by
    have h1 := isPolyTime_length_le isPolyTime_bits_id (isPolyTime_fun_const [false])
    refine isPolyTime_congr (IsPolyTime.combine (fun a b => a && !b) h1 isPolyTime_isEmpty_bits)
      (fun s => ?_)
    rcases s with _ | ⟨b, _ | ⟨c, s⟩⟩ <;> simp [bitDecode_bool]
  isPolyTime_decodeD := by
    have h1 := isPolyTime_length_le isPolyTime_bits_id (isPolyTime_fun_const [false])
    refine isPolyTime_congr (IsPolyTime.combine (fun a b => a && b) isPolyTime_headD h1)
      (fun s => ?_)
    rcases s with _ | ⟨b, _ | ⟨c, s⟩⟩ <;> simp [decodeD, bitDecode_bool]

/-! ### `ℕ` -/

/-- **Normalizing step for binary numbers.** The state is the last bit read (`none` before the
first); each bit $b$ is copied and becomes the state: `natNormStep q b = (some b, [b])`. -/
def natNormStep : Option Bool → Bool → Option Bool × List Bool := fun _ b => (some b, [b])

/-- **Normalizing finish for binary numbers.** After a last bit `false` the scan appends `true`;
otherwise nothing: `natNormFinish (some false) = [true]` and `natNormFinish q = []` else. -/
def natNormFinish : Option Bool → List Bool
  | some false => [true]
  | _ => []

/-- **Normal form of a binary number.** `natNorm s` is `s`, followed by `true` when `s` ends
with `false`: the canonical encoding of the number that `s` decodes to. -/
def natNorm : List Bool → List Bool := scan natNormStep natNormFinish none

theorem scan_natNorm : ∀ (l : List Bool) (q : Option Bool),
    scan natNormStep natNormFinish q l = l ++ natNormFinish (l.getLast?.or q)
  | [], q => by simp [scan]
  | b :: l, q => by
    have hq : (b :: l).getLast?.or q = l.getLast?.or (some b) := by
      cases h : l.getLast? <;> simp [List.getLast?_cons, h]
    simp only [scan, natNormStep, List.cons_append, scan_natNorm l, hq,
      List.nil_append]

theorem encodePosNum_decodePosNum : ∀ l : List Bool,
    Computability.encodePosNum (Computability.decodePosNum l) =
      l ++ (if l.getLast? = some true then [] else [true])
  | [] => by simp [Computability.decodePosNum, Computability.encodePosNum]
  | false :: l => by
    simp only [Computability.decodePosNum, Computability.encodePosNum,
      encodePosNum_decodePosNum l, List.cons_append, List.getLast?_cons]
    cases l.getLast? <;> simp
  | true :: l => by
    by_cases hl : l = []
    · subst hl
      simp [Computability.decodePosNum, Computability.encodePosNum]
    · obtain ⟨y, hy⟩ : ∃ y, l.getLast? = some y :=
        Option.isSome_iff_exists.1 (by simpa [List.getLast?_isSome] using hl)
      simp only [Computability.decodePosNum, hl, ↓reduceIte, Computability.encodePosNum,
        encodePosNum_decodePosNum l, List.cons_append, List.getLast?_cons, hy]
      simp

theorem bitEncode_decodeNat (l : List Bool) :
    bitEncode (Computability.decodeNat l) = natNorm l := by
  rw [bitEncode_nat, natNorm, scan_natNorm]
  cases l with
  | nil => rfl
  | cons b l' =>
    have h : Computability.encodeNat (Computability.decodeNat (b :: l')) =
        Computability.encodePosNum (Computability.decodePosNum (b :: l')) := by
      simp [Computability.encodeNat, Computability.decodeNat, Computability.decodeNum,
        Computability.encodeNum]
    obtain ⟨y, hy⟩ : ∃ y, (b :: l').getLast? = some y :=
      Option.isSome_iff_exists.1 (by simp [List.getLast?_isSome])
    rw [h, encodePosNum_decodePosNum, hy]
    cases y <;> simp [natNormFinish]

theorem bitDecode_nat (s : List Bool) :
    bitDecode (α := ℕ) s = some (Computability.decodeNat s) := rfl

instance : PolyDecode ℕ where
  isPolyTime_isSome := isPolyTime_congr (isPolyTime_fun_const true)
    (fun s => by simp [bitDecode_nat])
  isPolyTime_decodeD := polyDecode (isPolyTime_congr (polyScan natNormStep natNormFinish none)
    (fun s => by
      simp only [decodeD, bitDecode_nat, Option.getD_some]
      exact (bitEncode_decodeNat s).symm))

/-! ### Products -/

theorem eq_delimit_of_undelimit : ∀ {s p r : List Bool}, undelimit s = some (p, r) →
    s = delimit p ++ r
  | [], _, _, h => by simp [undelimit] at h
  | [true], _, _, h => by simp [undelimit] at h
  | false :: rest, p, r, h => by
    simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | true :: b :: input, p, r, h => by
    simp only [undelimit, Option.map_eq_some_iff] at h
    obtain ⟨⟨p', r'⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [eq_delimit_of_undelimit h']
    rfl

theorem bitDecode_prod {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (s : List Bool) : bitDecode (α := α × β) s =
      match undelimit s with
      | none => none
      | some (block, rest) =>
        match bitDecode block, bitDecode rest with
        | some a, some b => some (a, b)
        | _, _ => none := rfl

theorem bitDecode_prod_of_undelimit {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {s p r : List Bool} (h : undelimit s = some (p, r)) :
    bitDecode (α := α × β) s =
      ((bitDecode (α := α) p).bind fun a => (bitDecode (α := β) r).map fun b => (a, b)) := by
  rw [bitDecode_prod, h]
  rcases ha : bitDecode (α := α) p with _ | a <;> rcases hb : bitDecode (α := β) r with _ | b <;>
    simp [ha, hb]

theorem bitDecode_prod_of_undelimit_none {α β : Type} [BitstringEncoding α]
    [BitstringEncoding β] {s : List Bool} (h : undelimit s = none) :
    bitDecode (α := α × β) s = none := by
  rw [bitDecode_prod, h]

instance {α β : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α] [BitstringEncoding β]
    [Inhabited β] [PolyDecode β] : PolyDecode (α × β) := by
  have hA := (polyField true false).comp (PolyDecode.isPolyTime_isSome (α := α))
  have hB := (polyField false true).comp (PolyDecode.isPolyTime_isSome (α := β))
  have hv : IsPolyTime fun s => (undelimit s).isSome &&
      ((bitDecode (α := α) (field true false s)).isSome &&
        (bitDecode (α := β) (field false true s)).isSome) :=
    IsPolyTime.combine (· && ·) polyUndelimitIsSome (IsPolyTime.combine (· && ·) hA hB)
  have hvalid : ∀ s, (bitDecode (α := α × β) s).isSome = ((undelimit s).isSome &&
      ((bitDecode (α := α) (field true false s)).isSome &&
        (bitDecode (α := β) (field false true s)).isSome)) := by
    intro s
    rcases h : undelimit s with _ | ⟨p, r⟩
    · simp [bitDecode_prod_of_undelimit_none h]
    · obtain rfl := eq_delimit_of_undelimit h
      have hn := bitDecode_prod_of_undelimit (α := α) (β := β) h
      rcases ha : bitDecode (α := α) p with _ | a <;>
        rcases hb : bitDecode (α := β) r with _ | b <;> simp [hn, ha, hb, field_delimit]
  refine ⟨isPolyTime_congr hv (fun s => (hvalid s).symm), ?_⟩
  have hp : IsPolyTime fun s => ((decodeD (α := α) (field true false s),
      decodeD (α := β) (field false true s)) : α × β) :=
    isPolyTime_pair ((polyField true false).comp PolyDecode.isPolyTime_decodeD)
      ((polyField false true).comp PolyDecode.isPolyTime_decodeD)
  have hd : IsPolyTime fun s => if (bitDecode (α := α × β) s).isSome then
      bitEncode ((decodeD (α := α) (field true false s),
        decodeD (α := β) (field false true s)) : α × β)
      else bitEncode (default : α × β) :=
    isPolyTime_congr (polyAppend (isPolyTime_ite_nil (isPolyTime_congr hv
      (fun s => (hvalid s).symm)) (hp.comp polyEncode)) (isPolyTime_ite_nil
      (isPolyTime_not (isPolyTime_congr hv (fun s => (hvalid s).symm)))
      (polyConst (bitEncode (default : α × β))))) (fun s => by
        cases bitDecode (α := α × β) s <;> simp)
  refine polyDecode (isPolyTime_congr hd (fun s => ?_))
  rcases h : undelimit s with _ | ⟨p, r⟩
  · simp [decodeD, bitDecode_prod_of_undelimit_none h]
  · obtain rfl := eq_delimit_of_undelimit h
    have hn := bitDecode_prod_of_undelimit (α := α) (β := β) h
    rcases ha : bitDecode (α := α) p with _ | a <;> rcases hb : bitDecode (α := β) r with _ | b <;>
      simp [decodeD, hn, ha, hb, field_delimit]

/-! ### Lists -/

theorem eq_flatten_of_undelimitBlocksAux : ∀ (fuel : ℕ) {s : List Bool} {bs : List (List Bool)},
    undelimitBlocksAux fuel s = some bs → s = (bs.map delimit).flatten
  | _, [], bs, h => by
    simp only [undelimitBlocksAux, Option.some.injEq] at h
    subst h
    rfl
  | 0, _ :: _, _, h => by simp [undelimitBlocksAux] at h
  | fuel + 1, c :: s, bs, h => by
    simp only [undelimitBlocksAux, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨p, r⟩, hp, bs', hbs', rfl⟩ := h
    rw [eq_delimit_of_undelimit hp, eq_flatten_of_undelimitBlocksAux fuel (s := r) hbs']
    simp

theorem eq_flatten_of_undelimitBlocks {s : List Bool} {bs : List (List Bool)}
    (h : undelimitBlocks s = some bs) : s = (bs.map delimit).flatten :=
  eq_flatten_of_undelimitBlocksAux _ h

theorem bitDecode_list {α : Type} [BitstringEncoding α] (s : List Bool) :
    bitDecode (α := List α) s = (undelimitBlocks s).bind (·.mapM bitDecode) := rfl

theorem mapM_bitDecode_of_all {α : Type} [BitstringEncoding α] [Inhabited α] :
    ∀ bs : List (List Bool), bs.all (fun b => (bitDecode (α := α) b).isSome) = true →
      bs.mapM (bitDecode (α := α)) = some (bs.map decodeD)
  | [], _ => rfl
  | b :: bs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h.1
    simp [List.mapM_cons, ha, mapM_bitDecode_of_all bs h.2, decodeD]

theorem mapM_bitDecode_of_not_all {α : Type} [BitstringEncoding α] :
    ∀ bs : List (List Bool), bs.all (fun b => (bitDecode (α := α) b).isSome) = false →
      bs.mapM (bitDecode (α := α)) = none
  | [], h => by simp at h
  | b :: bs, h => by
    rcases ha : bitDecode (α := α) b with _ | a
    · simp [List.mapM_cons, ha]
    · have h' : bs.all (fun b => (bitDecode (α := α) b).isSome) = false := by
        simpa [ha] using h
      simp [List.mapM_cons, ha, mapM_bitDecode_of_not_all bs h']

/-- **States of block-by-block list decoding.** `List Bool × List α × Bool`: the rest of the
input, the decoded elements so far and whether every block so far decoded. -/
abbrev ListDecState (α : Type) := List Bool × List α × Bool

/-- **One step of list decoding.** On a state $(r, a, o)$ with $r$ nonempty, let $p$ and $r'$ be
the payload of the first frame of $r$ and the rest after it: the next state is
$(r', a \mathbin{+\!\!+} [\mathrm{decodeD}(p)], o \wedge [p \text{ decodes}])$. With $r$ empty the
state is unchanged. -/
def listDecStep {α : Type} [BitstringEncoding α] [Inhabited α] (st : ListDecState α) :
    ListDecState α :=
  if st.1.isEmpty then st
  else (field false true st.1, st.2.1 ++ [decodeD (field true false st.1)],
    st.2.2 && (bitDecode (α := α) (field true false st.1)).isSome)

theorem listDecStep_iterate_nil {α : Type} [BitstringEncoding α] [Inhabited α]
    (a : List α) (o : Bool) : ∀ k, (listDecStep (α := α))^[k] ([], a, o) = ([], a, o)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    exact listDecStep_iterate_nil a o k

theorem listDecStep_iterate_frames {α : Type} [BitstringEncoding α] [Inhabited α] :
    ∀ (bs : List (List Bool)) (a : List α) (o : Bool) (k : ℕ), bs.length ≤ k →
      (listDecStep (α := α))^[k] ((bs.map delimit).flatten, a, o) =
        ([], a ++ bs.map decodeD, o && bs.all fun b => (bitDecode (α := α) b).isSome)
  | [], a, o, k, _ => by simpa using listDecStep_iterate_nil a o k
  | b :: bs, a, o, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [Function.iterate_succ_apply]
    have hs : listDecStep (α := α) (((b :: bs).map delimit).flatten, a, o) =
        ((bs.map delimit).flatten, a ++ [decodeD b],
          o && (bitDecode (α := α) b).isSome) := by
      simp [listDecStep, field_delimit, isEmpty_delimit]
    rw [hs, listDecStep_iterate_frames bs _ _ k (by simp at hk; omega)]
    simp [Bool.and_assoc]

/-- **Raw step of list decoding** on the encoding of a state (`listDecRaw_encode`). -/
def listDecRaw {α : Type} [BitstringEncoding α] [Inhabited α] (s : List Bool) : List Bool :=
  (if !(unframeBits (field true false s)).isEmpty then
    delimit (bitEncode (field false true (unframeBits (field true false s)))) ++
      (delimit (field true false (field false true s) ++
        delimit (bitEncode (decodeD (α := α) (field true false
          (unframeBits (field true false s)))))) ++
        [(field false true (field false true s)).headD false &&
          (bitDecode (α := α) (field true false (unframeBits (field true false s)))).isSome])
    else []) ++
  (if (unframeBits (field true false s)).isEmpty then s else [])

theorem listDecRaw_encode {α : Type} [BitstringEncoding α] [Inhabited α]
    (st : ListDecState α) : listDecRaw (α := α) (bitEncode st) = bitEncode (listDecStep st) := by
  rcases st with ⟨r, a, o⟩
  by_cases hr : r.isEmpty
  · simp [listDecRaw, listDecStep, encode_prod, field_delimit, unframeBits_encode, hr]
  · simp [listDecRaw, listDecStep, encode_prod, field_delimit, unframeBits_encode, hr,
      encode_append_singleton, encode_bool]

theorem isPolyTime_listDecStep {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α] :
    IsPolyTime (listDecStep (α := α)) := by
  have hR := (polyField true false).comp isPolyTime_unframeBits
  have hP := hR.comp (polyField true false)
  have hne := isPolyTime_not (hR.comp isPolyTime_isEmpty_bits)
  have h₁ := ((hR.comp (polyField false true)).comp (polyEncode (α := List Bool))).comp
    polyDelimit
  have h₂ := (polyAppend ((polyField false true).comp (polyField true false))
    (((hP.comp PolyDecode.isPolyTime_decodeD).comp (polyEncode (α := α))).comp
      polyDelimit)).comp polyDelimit
  have h₃ := (IsPolyTime.combine (· && ·)
    (((polyField false true).comp (polyField false true)).comp isPolyTime_headD)
    (hP.comp (PolyDecode.isPolyTime_isSome (α := α)))).comp isPolyTime_singleton
  have hraw : IsPolyTime (listDecRaw (α := α)) :=
    isPolyTime_congr (polyAppend (isPolyTime_ite_nil hne (polyAppend h₁ (polyAppend h₂ h₃)))
      (isPolyTime_ite_nil (hR.comp isPolyTime_isEmpty_bits) isPolyTime_bits_id))
      (fun s => rfl)
  exact polyEncoded hraw listDecRaw_encode

theorem length_field_false_true_le (w : List Bool) : (field false true w).length ≤ w.length := by
  have := field_length w
  omega

theorem length_field_true_false_le (w : List Bool) : (field true false w).length ≤ w.length := by
  have := field_length w
  omega

/-- **Running list decoding.** The decoded elements and the flag after $n + 1$ steps of
`listDecStep` from $(s, [], \mathrm{true})$, where $n$ is the length of the encoding of that
state. -/
def listDecRun {α : Type} [BitstringEncoding α] [Inhabited α] (s : List Bool) :
    List α × Bool :=
  ((listDecStep (α := α))^[(bitEncode ((s, [], true) : ListDecState α)).length + 1]
    (s, [], true)).2

theorem isPolyTime_listDecRun {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α] :
    IsPolyTime (listDecRun (α := α)) := by
  obtain ⟨q, hq⟩ := (PolyDecode.isPolyTime_raw (isPolyTime_fun_id (α := α))).length_bound
  have hstart : IsPolyTime fun s : List Bool => ((s, [], true) : ListDecState α) :=
    isPolyTime_pair isPolyTime_bits_id (isPolyTime_pair (isPolyTime_fun_const [])
      (isPolyTime_fun_const true))
  have hstep : ∀ (st : ListDecState α),
      (listDecStep st).1.length ≤ st.1.length ∧
      (bitEncode (listDecStep st).2.1).length ≤
        (bitEncode st.2.1).length + (2 * q.eval st.1.length + 1) := by
    rintro ⟨r, a, o⟩
    cases hr : r.isEmpty
    · have h1 := length_field_false_true_le r
      have h2 := (hq (field true false r)).trans
        (TM2Composition.eval_mono q (length_field_true_false_le r))
      simp only [listDecStep, hr, Bool.false_eq_true, ↓reduceIte, encode_append_singleton,
        List.length_append, length_delimit]
      exact ⟨h1, by omega⟩
    · simp [listDecStep, hr]
  have hiter : ∀ (st : ListDecState α) (k : ℕ),
      ((listDecStep (α := α))^[k] st).1.length ≤ st.1.length ∧
      (bitEncode ((listDecStep (α := α))^[k] st).2.1).length ≤
        (bitEncode st.2.1).length + k * (2 * q.eval st.1.length + 1) := by
    intro st k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2⟩ := hstep ((listDecStep (α := α))^[k] st)
      have h3 := TM2Composition.eval_mono q ih.1
      refine ⟨h1.trans ih.1, ?_⟩
      rw [Nat.succ_mul]
      omega
  refine (isPolyTime_iterate_start hstart isPolyTime_listDecStep
    (Polynomial.X + (Polynomial.X + 1) * (Polynomial.C 4 * q + Polynomial.C 2)) ?_).comp
    isPolyTime_fun_snd
  intro s i hi
  have hN : (bitEncode ((s, [], true) : ListDecState α)).length = 6 * s.length + 3 := by
    simp only [encode_prod, List.length_append, length_delimit, length_encode_bits, encode_nil,
      encode_bool, List.length_nil, List.length_singleton]
    omega
  obtain ⟨h1, h2⟩ := hiter ((s, [], true) : ListDecState α) i
  rcases hst : (listDecStep (α := α))^[i] ((s, [], true) : ListDecState α) with ⟨r, a, o⟩
  rw [hst] at h1 h2
  simp only [encode_nil, List.length_nil, Nat.zero_add] at h1 h2
  have hlen : (bitEncode ((r, a, o) : ListDecState α)).length =
      6 * r.length + 2 * (bitEncode a).length + 3 := by
    simp only [encode_prod, List.length_append, length_delimit, length_encode_bits, encode_bool,
      List.length_singleton]
    omega
  have hm := TM2Composition.eval_mono q (show s.length ≤ 6 * s.length + 3 by omega)
  have hle : i * (4 * q.eval s.length + 2) ≤
      (6 * s.length + 3 + 1) * (4 * q.eval (6 * s.length + 3) + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have he : i * (4 * q.eval s.length + 2) = 2 * (i * (2 * q.eval s.length + 1)) := by ring
  rw [hlen, hN]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_C]
  omega

theorem listDecRun_frames {α : Type} [BitstringEncoding α] [Inhabited α]
    (bs : List (List Bool)) : listDecRun (α := α) (bs.map delimit).flatten =
      (bs.map decodeD, bs.all fun b => (bitDecode (α := α) b).isSome) := by
  rw [listDecRun, listDecStep_iterate_frames]
  · simp
  · have h := length_le_length_flatten_delimit bs
    simp only [encode_prod, List.length_append, length_delimit, length_encode_bits]
    omega

instance {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α] :
    PolyDecode (List α) := by
  have hrun := isPolyTime_listDecRun (α := α)
  have hv : IsPolyTime fun s => (undelimitBlocks s).isSome && (listDecRun (α := α) s).2 :=
    IsPolyTime.combine (· && ·) polyUndelimitBlocksIsSome (hrun.comp isPolyTime_fun_snd)
  have hvalid : ∀ s, (bitDecode (α := List α) s).isSome =
      ((undelimitBlocks s).isSome && (listDecRun (α := α) s).2) := by
    intro s
    rcases h : undelimitBlocks s with _ | bs
    · simp [bitDecode_list, h]
    · rw [bitDecode_list, h, eq_flatten_of_undelimitBlocks h, listDecRun_frames]
      cases hall : bs.all fun b => (bitDecode (α := α) b).isSome
      · simp [mapM_bitDecode_of_not_all bs hall]
      · simp [mapM_bitDecode_of_all bs hall]
  have hv' := isPolyTime_congr hv (fun s => (hvalid s).symm)
  refine ⟨hv', ?_⟩
  refine polyDecode (isPolyTime_congr (polyAppend (isPolyTime_ite_nil hv'
    ((hrun.comp isPolyTime_fun_fst).comp (polyEncode (α := List α))))
    (isPolyTime_ite_nil (isPolyTime_not hv') (polyConst (bitEncode ([] : List α)))))
    (fun s => ?_))
  rcases h : undelimitBlocks s with _ | bs
  · simp [decodeD, bitDecode_list, h, encode_nil]
    rfl
  · have hs := eq_flatten_of_undelimitBlocks h
    cases hall : bs.all fun b => (bitDecode (α := α) b).isSome
    · have hn : bitDecode (α := List α) s = none := by
        rw [bitDecode_list, h]
        simp [mapM_bitDecode_of_not_all bs hall]
      simp [decodeD, hn, encode_nil]
      rfl
    · have hn : bitDecode (α := List α) s = some (bs.map decodeD) := by
        rw [bitDecode_list, h]
        simp [mapM_bitDecode_of_all bs hall]
      rw [hs] at hn ⊢
      simp [decodeD, hn, listDecRun_frames]

end Cslib.Complexity.PolynomialEncoding
