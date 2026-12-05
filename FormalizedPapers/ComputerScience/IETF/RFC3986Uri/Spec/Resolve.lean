/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC3986Uri.Spec.Syntax

/-!
# Reference resolution (RFC 3986 §5.2)

`rdsLoop` transcribes the §5.2.4 `remove_dot_segments` loop rule by rule
(A through E) over an input and an output buffer. Every iteration removes at
least one byte from the input buffer, so the input length is enough fuel
(`removeDotSegments`). `merge` is §5.2.3 and `resolve` is the strict §5.2.2
transform.
-/

namespace Rfc3986Uri

/-- §5.2.4 step C: remove the last segment and its preceding `/` (if any) from
the output buffer. -/
def dropLastSeg (out : Bytes) : Bytes := ((out.reverse.dropWhile (· != 47)).drop 1).reverse

/-- §5.2.4 step E: the first path segment of the input, including its initial
`/` if any, up to but not including the next `/`. -/
def firstSeg : Bytes → Bytes
  | 47 :: rest => 47 :: rest.takeWhile (· != 47)
  | inp => inp.takeWhile (· != 47)

/-- §5.2.4 step 2, with fuel. -/
def rdsLoop : Nat → Bytes → Bytes → Bytes
  | 0, _, out => out
  | _ + 1, [], out => out
  | n + 1, inp, out =>
    if [46, 46, 47].isPrefixOf inp then rdsLoop n (inp.drop 3) out            -- A "../"
    else if [46, 47].isPrefixOf inp then rdsLoop n (inp.drop 2) out           -- A "./"
    else if [47, 46, 47].isPrefixOf inp then rdsLoop n (47 :: inp.drop 3) out -- B "/./"
    else if inp == [47, 46] then rdsLoop n [47] out                           -- B "/."
    else if [47, 46, 46, 47].isPrefixOf inp then
      rdsLoop n (47 :: inp.drop 4) (dropLastSeg out)                          -- C "/../"
    else if inp == [47, 46, 46] then rdsLoop n [47] (dropLastSeg out)         -- C "/.."
    else if inp == [46] || inp == [46, 46] then rdsLoop n [] out              -- D "." ".."
    else rdsLoop n (inp.drop (firstSeg inp).length) (out ++ firstSeg inp)     -- E

/-- §5.2.4 `remove_dot_segments`. -/
def removeDotSegments (p : Bytes) : Bytes := rdsLoop p.length p []

/-- §5.2.3 `merge`: with a base authority and empty base path, `"/" ++ ref`;
otherwise the base path up to and including its right-most `/`, then `ref`. -/
def merge (baseHasAuthority : Bool) (basePath refPath : Bytes) : Bytes :=
  if baseHasAuthority && basePath.isEmpty then 47 :: refPath
  else (basePath.reverse.dropWhile (· != 47)).reverse ++ refPath

/-- §5.2.2 strict transform of reference `r` against base `b`. -/
def resolve (b r : Components) : Components :=
  if r.scheme.isSome then { r with path := removeDotSegments r.path }
  else if r.authority.isSome then { r with scheme := b.scheme, path := removeDotSegments r.path }
  else if r.path.isEmpty then
    ⟨b.scheme, b.authority, b.path, if r.query.isSome then r.query else b.query, r.fragment⟩
  else if r.path.head? == some 47 then
    ⟨b.scheme, b.authority, removeDotSegments r.path, r.query, r.fragment⟩
  else
    ⟨b.scheme, b.authority, removeDotSegments (merge b.authority.isSome b.path r.path),
      r.query, r.fragment⟩

/-- Parse, resolve and recompose (§5.2.1-§5.3). -/
def resolveRef (base ref : Bytes) : Bytes := recompose (resolve (split base) (split ref))

/-- §5.1, §5.2.1: resolution of a valid URI reference against a base that is an
absolute URI (a valid URI with a scheme and no fragment); `none` otherwise.
`resolveRef` is the raw transform on any octets. The reference is transformed
as written: normalizing its triplets first is the caller's choice. -/
def resolveChecked (base ref : Bytes) : Option Bytes :=
  if validAbsoluteUri base && validUriReference ref then some (resolveRef base ref) else none

theorem drop_takeWhile_length (p : UInt8 → Bool) (l : Bytes) :
    l.drop (l.takeWhile p).length = l.dropWhile p := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases hx : p x = true <;> simp [hx, ih]

theorem firstSeg_spec (inp : Bytes) : firstSeg inp ++ inp.drop (firstSeg inp).length = inp := by
  unfold firstSeg
  split
  · simp [drop_takeWhile_length, List.takeWhile_append_dropWhile]
  · rw [drop_takeWhile_length]; exact List.takeWhile_append_dropWhile

theorem firstSeg_pos (c : UInt8) (rest : Bytes) : 0 < (firstSeg (c :: rest)).length := by
  unfold firstSeg
  split
  · simp
  · rename_i h
    have hc : c ≠ 47 := by intro hc; subst hc; exact h rest rfl
    simp [hc]

/-- A path without a `.` byte has no dot-segments: `remove_dot_segments` is the
identity on it. -/
theorem rdsLoop_no_dot (n : Nat) (inp out : Bytes) (hn : inp.length ≤ n)
    (hd : ∀ b ∈ inp, b ≠ 46) : rdsLoop n inp out = out ++ inp := by
  induction n generalizing inp out with
  | zero => simp at hn; subst hn; simp [rdsLoop]
  | succ n ih =>
    cases inp with
    | nil => simp [rdsLoop]
    | cons c rest =>
      have hc : c ≠ 46 := hd c (by simp)
      have hc' : (46 : UInt8) ≠ c := Ne.symm hc
      have hr : ∀ r, rest ≠ 46 :: r := by
        intro r hr; exact hd 46 (by simp [hr]) rfl
      have hA1 : ([46, 46, 47] : Bytes).isPrefixOf (c :: rest) = false := by
        simp [List.isPrefixOf, hc']
      have hA2 : ([46, 47] : Bytes).isPrefixOf (c :: rest) = false := by
        simp [List.isPrefixOf, hc']
      have hB : ([47, 46, 47] : Bytes).isPrefixOf (c :: rest) = false ∧
          ([47, 46, 46, 47] : Bytes).isPrefixOf (c :: rest) = false ∧
          (c :: rest == [47, 46]) = false ∧ (c :: rest == [47, 46, 46]) = false := by
        cases rest with
        | nil => simp [List.isPrefixOf]
        | cons d ds =>
          have hd2 : (46 : UInt8) ≠ d := fun h => hr ds (by rw [h])
          have hd3 : d ≠ 46 := Ne.symm hd2
          simp [List.isPrefixOf, hd2, hd3]
      have hD : (c :: rest == [46] || c :: rest == [46, 46]) = false := by
        simp [hc]
      simp only [rdsLoop, hA1, hA2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2, hD, Bool.false_eq_true,
        ite_false]
      have hsplit := firstSeg_spec (c :: rest)
      have hlen := firstSeg_pos c rest
      rw [ih _ _ (by
            have := congrArg List.length hsplit
            simp only [List.length_append, List.length_cons] at this hn ⊢
            omega)
          (by intro b hb; exact hd b (List.mem_of_mem_drop hb))]
      rw [List.append_assoc, hsplit]

theorem removeDotSegments_no_dot (p : Bytes) (hd : ∀ b ∈ p, b ≠ 46) :
    removeDotSegments p = p := by
  simpa [removeDotSegments] using rdsLoop_no_dot p.length p [] (Nat.le_refl _) hd

end Rfc3986Uri
