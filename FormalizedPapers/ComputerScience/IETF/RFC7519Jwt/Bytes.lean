/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7516Jose.Bytes

/-!
# Byte strings and compact-serialization segments

Tokens, segments and decoded values are lists of octets. `octets`, `dot` and the segmentation
`splitDots` (a split at every period that keeps empty segments) are the RFC 7516 development's;
`compactSplit` is the RFC 7515 §5.2 step 1 reading of `splitDots`.
-/

namespace Rfc7519.Jwt

open Jose

/-- RFC 7515 §5.2 step 1: exactly two delimiting periods, giving three segments. -/
def compactSplit (t : List UInt8) : Option (List UInt8 × List UInt8 × List UInt8) :=
  match splitDots t with
  | [h, c, s] => some (h, c, s)
  | _ => none

/-- `compactSplit` succeeds exactly when `splitDots` returns three segments. -/
theorem compactSplit_eq_some_iff_splitDots {t h c s : List UInt8} :
    compactSplit t = some (h, c, s) ↔ splitDots t = [h, c, s] := by
  unfold compactSplit
  split
  · rename_i h' c' s' e
    simp [e]
  · rename_i hne
    simp only [reduceCtorEq, false_iff]
    exact hne h c s

/-- The RFC reading: `t` splits into `(h, c, s)` exactly when it is the three period-free
segments joined by two periods. -/
theorem compactSplit_eq_some {t h c s : List UInt8} :
    compactSplit t = some (h, c, s) ↔
      t = h ++ dot :: (c ++ dot :: s) ∧ dot ∉ h ∧ dot ∉ c ∧ dot ∉ s := by
  rw [compactSplit_eq_some_iff_splitDots]
  constructor
  · intro e
    have e' : splitBy dot t = [h, c, s] := e
    have hn := splitBy_not_mem (sep := dot) t
    have ht := intercalate_splitBy dot t
    rw [e'] at hn ht
    refine ⟨?_, hn h (by simp), hn c (by simp), hn s (by simp)⟩
    rw [← ht]
    simp [List.intercalate]
  · rintro ⟨rfl, hh, hc, hs⟩
    exact splitDots_three hh hc hs

end Rfc7519.Jwt
