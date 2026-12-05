/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8259Json.Spec.Lexical

/-!
# JSON Pointer (RFC 6901)

`parsePointer` reads a pointer's JSON string form (§3, §5) into its unescaped
reference tokens; `eval` follows them through a value (§4). A pointer that
does not parse, or that references no value, gives `none` (§7: both are
error conditions).
-/

namespace Rfc8259Json.Spec.Pointer

/-- §3–§4 unescaping of one reference token: `~1` is `/`, `~0` is `~`, read
left to right, so `~01` is `~1` and never `/`. Any other `~` is invalid
(`escaped = "~" ( "0" / "1" )`). -/
def unescapeToken : List Char → Option (List Char)
  | [] => some []
  | c :: r =>
    if c = '~' then
      match r with
      | d :: r' =>
        if d = '1' then (unescapeToken r').map ('/' :: ·)
        else if d = '0' then (unescapeToken r').map ('~' :: ·)
        else none
      | [] => none
    else (unescapeToken r).map (c :: ·)

/-- Splits on every `/`. -/
def splitSlash : List Char → List (List Char)
  | [] => [[]]
  | c :: r =>
    if c = '/' then [] :: splitSlash r
    else
      match splitSlash r with
      | t :: ts => (c :: t) :: ts
      | [] => [[c]]

/-- §3 `json-pointer = *( "/" reference-token )`: the unescaped tokens. -/
def parsePointer : List Char → Option (List (List Char))
  | [] => some []
  | c :: r => if c = '/' then (splitSlash r).mapM unescapeToken else none

/-- §4 array index: `array-index = %x30 / ( %x31-39 *(%x30-39) )`. -/
def arrayIndex : List Char → Option Nat
  | [] => none
  | c :: r =>
    if c = '0' then (if r.isEmpty then some 0 else none)
    else if isDigit c && r.all isDigit then some (digitsValue (c :: r)) else none

/-- The value of the first member named `k` (RFC 7396's `Target[Name]`). -/
def lookup {N : Type} (k : List Char) : List (List Char × Value N) → Option (Value N)
  | [] => none
  | (k', v) :: ms => if k' = k then some v else lookup k ms

/-- §4: the member named `k` when exactly one member has that name. "If a
referenced member name is not unique in an object, the member that is
referenced is undefined, and evaluation fails." -/
def member {N : Type} (k : List Char) (ms : List (List Char × Value N)) : Option (Value N) :=
  match ms.filter (fun m => decide (m.1 = k)) with
  | [m] => some m.2
  | _ => none

/-- §4 evaluation. On an object the token names a member, which must be
unique; on an array it is an index (`-` names the nonexistent element after
the last, so it, like an index past the end, references no value); any other
value has no children. -/
def eval {N : Type} : Value N → List (List Char) → Option (Value N)
  | v, [] => some v
  | .obj ms, t :: ts =>
    match member t ms with
    | some v => eval v ts
    | none => none
  | .arr xs, t :: ts =>
    match arrayIndex t with
    | some i =>
      match xs[i]? with
      | some v => eval v ts
      | none => none
    | none => none
  | _, _ :: _ => none

/-- Resolves a pointer string against a value. -/
def resolve {N : Type} (v : Value N) (p : List Char) : Option (Value N) :=
  match parsePointer p with
  | some ts => eval v ts
  | none => none

mutual
/-- Every object in the value has distinct member names (true of every value a
reader that refuses or merges repeated names returns). -/
def distinctNames {N : Type} : Value N → Bool
  | .arr xs => distinctNamesList xs
  | .obj ms => decide ((ms.map Prod.fst).Nodup) && distinctNamesMembers ms
  | _ => true
/-- `distinctNames` for every element. -/
def distinctNamesList {N : Type} : List (Value N) → Bool
  | [] => true
  | x :: xs => distinctNames x && distinctNamesList xs
/-- `distinctNames` for every member value. -/
def distinctNamesMembers {N : Type} : List (List Char × Value N) → Bool
  | [] => true
  | (_, v) :: ms => distinctNames v && distinctNamesMembers ms
end

theorem filter_name_nil {N : Type} (k : List Char) :
    ∀ ms : List (List Char × Value N), k ∉ ms.map Prod.fst → ms.filter (fun m => decide (m.1 = k)) = []
  | [], _ => rfl
  | (k', v) :: ms, h => by
    have hk : k' ≠ k := fun e => h (e ▸ List.mem_cons_self)
    have ht : k ∉ ms.map Prod.fst := fun hm => h (List.mem_cons_of_mem _ hm)
    rw [List.filter_cons_of_neg (by simpa using hk)]
    exact filter_name_nil k ms ht

/-- With distinct names, the unique member is the first member. -/
theorem lookup_eq_member {N : Type} (k : List Char) :
    ∀ ms : List (List Char × Value N), (ms.map Prod.fst).Nodup → lookup k ms = member k ms
  | [], _ => rfl
  | (k', v) :: ms, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases hk : k' = k
    · subst hk
      have hf : ms.filter (fun m => decide (m.1 = k')) = [] := filter_name_nil k' ms h.1
      simp [lookup, member, hf]
    · have ih := lookup_eq_member k ms h.2
      simp only [lookup, hk, ite_false, ih, member, List.filter_cons, decide_false]
      rfl

theorem distinctNamesList_getElem? {N : Type} :
    ∀ (xs : List (Value N)) (i : Nat) (x : Value N), distinctNamesList xs = true → xs[i]? = some x →
      distinctNames x = true
  | [], _, _, _, h => by simp at h
  | y :: ys, 0, x, hd, h => by
    simp only [distinctNamesList, Bool.and_eq_true] at hd
    simp at h; subst h; exact hd.1
  | y :: ys, i + 1, x, hd, h => by
    simp only [distinctNamesList, Bool.and_eq_true] at hd
    simp at h
    exact distinctNamesList_getElem? ys i x hd.2 h

theorem distinctNamesMembers_lookup {N : Type} (k : List Char) :
    ∀ (ms : List (List Char × Value N)) (x : Value N), distinctNamesMembers ms = true → lookup k ms = some x →
      distinctNames x = true
  | [], _, _, h => by simp [lookup] at h
  | (k', v) :: ms, x, hd, h => by
    simp only [distinctNamesMembers, Bool.and_eq_true] at hd
    by_cases hk : k' = k
    · simp [lookup, hk] at h; subst h; exact hd.1
    · simp only [lookup, hk, ite_false] at h
      exact distinctNamesMembers_lookup k ms x hd.2 h

end Rfc8259Json.Spec.Pointer
