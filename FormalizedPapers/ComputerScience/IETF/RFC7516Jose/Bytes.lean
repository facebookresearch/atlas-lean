/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Octet strings and compact-serialization segments

Tokens, segments and decoded values are lists of octets. `splitBy` splits at every
separator, and `splitDots` reads the segments of a compact serialization (RFC 7515 §7.1,
RFC 7516 §7.1).
-/

namespace Jose

/-- UTF-8 octets of a Lean string literal. -/
def octets (s : String) : List UInt8 := s.toUTF8.data.toList

/-- The period that separates compact-serialization segments. -/
abbrev dot : UInt8 := 0x2e

/-- The colon octet. -/
abbrev colon : UInt8 := 0x3a

/-- Split at every separator: `k` separators give `k + 1` parts (`""` gives `[""]`). -/
def splitBy (sep : UInt8) : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: bs =>
    let rest := splitBy sep bs
    if b = sep then [] :: rest
    else (b :: rest.headD []) :: rest.tail

/-- The segments of a compact serialization, split at every period. -/
abbrev splitDots : List UInt8 → List (List UInt8) := splitBy dot

theorem splitBy_of_not_mem {sep : UInt8} : ∀ {a : List UInt8}, sep ∉ a → splitBy sep a = [a]
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have ih := splitBy_of_not_mem (a := xs) (fun m => h (List.mem_cons_of_mem _ m))
    simp [splitBy, hx, ih]

theorem splitBy_append {sep : UInt8} : ∀ {a : List UInt8} (r : List UInt8), sep ∉ a →
    splitBy sep (a ++ sep :: r) = a :: splitBy sep r
  | [], r, _ => by simp [splitBy]
  | x :: xs, r, h => by
    have hx : x ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have ih := splitBy_append (a := xs) r (fun m => h (List.mem_cons_of_mem _ m))
    simp [splitBy, hx, ih]

/-- Every part is free of the separator. -/
theorem splitBy_not_mem {sep : UInt8} : ∀ (t : List UInt8), ∀ s ∈ splitBy sep t, sep ∉ s
  | [] => by simp [splitBy]
  | b :: bs => by
    have ih := splitBy_not_mem (sep := sep) bs
    by_cases hb : b = sep
    · intro s hs
      simp only [splitBy, hb, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | hs
      · simp
      · exact ih s hs
    · intro s hs
      simp only [splitBy, hb, ↓reduceIte, List.mem_cons] at hs
      rcases hs with rfl | hs
      · intro m
        simp only [List.mem_cons] at m
        rcases m with m | m
        · exact hb m.symm
        · cases e : splitBy sep bs with
          | nil => simp [e] at m
          | cons s' ss => exact ih s' (by simp [e]) (by simpa [e] using m)
      · exact ih s (List.mem_of_mem_tail hs)

theorem splitBy_ne_nil (sep : UInt8) : ∀ t : List UInt8, splitBy sep t ≠ []
  | [] => by simp [splitBy]
  | b :: bs => by by_cases hb : b = sep <;> simp [splitBy, hb]

private theorem intercalate_cons_head (sep b : UInt8) (s : List UInt8) :
    ∀ ss : List (List UInt8),
      List.intercalate [sep] ((b :: s) :: ss) = b :: List.intercalate [sep] (s :: ss)
  | [] => by simp [List.intercalate]
  | s2 :: ss => by simp [List.intercalate, List.intersperse]

/-- Joining the parts with the separator gives back the input. -/
theorem intercalate_splitBy (sep : UInt8) : ∀ t : List UInt8,
    List.intercalate [sep] (splitBy sep t) = t
  | [] => by simp [splitBy]
  | b :: bs => by
    have ih := intercalate_splitBy sep bs
    obtain ⟨s, ss, e⟩ : ∃ s ss, splitBy sep bs = s :: ss := by
      cases h : splitBy sep bs with
      | nil => exact absurd h (splitBy_ne_nil sep bs)
      | cons s ss => exact ⟨s, ss, rfl⟩
    rw [e] at ih
    by_cases hb : b = sep
    · subst hb
      simp only [splitBy, ↓reduceIte, e]
      simp [List.intercalate, List.intersperse] at ih ⊢
      cases ss <;> simp_all [List.intersperse]
    · simp only [splitBy, hb, ↓reduceIte, e, List.headD_cons, List.tail_cons]
      rw [intercalate_cons_head, ih]

/-- Serializing five period-free segments and splitting gives them back (RFC 7516 §7.1). -/
theorem splitDots_five {a b c d e : List UInt8} (ha : dot ∉ a) (hb : dot ∉ b) (hc : dot ∉ c)
    (hd : dot ∉ d) (he : dot ∉ e) :
    splitDots (a ++ dot :: (b ++ dot :: (c ++ dot :: (d ++ dot :: e)))) = [a, b, c, d, e] := by
  show splitBy dot _ = _
  rw [splitBy_append _ ha, splitBy_append _ hb, splitBy_append _ hc, splitBy_append _ hd,
    splitBy_of_not_mem he]

/-- The same for the three segments of a JWS (RFC 7515 §7.1). -/
theorem splitDots_three {a b c : List UInt8} (ha : dot ∉ a) (hb : dot ∉ b) (hc : dot ∉ c) :
    splitDots (a ++ dot :: (b ++ dot :: c)) = [a, b, c] := by
  show splitBy dot _ = _
  rw [splitBy_append _ ha, splitBy_append _ hb, splitBy_of_not_mem hc]

end Jose
