/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC6724AddrSel.Spec

/-! RFC 6724 §10.2 examples 1 to 9, through the specification, with the sources the RFC chooses;
examples 5 and 6 also set the home, care-of and deprecated facts the RFC gives for them. Then an
input that `rules` ranks; a rule 4 cycle, on which `sortDest`'s order is its own choice; and two
boundary checks of `mapped`. -/

namespace Rfc6724Test

open Rfc6724.AddrSel

/-- A destination with a defined source and no rule 3, 4 or 7 facts, and the typical prefix
length of erratum 6971 for its source: 128 bits for an IPv4-mapped source, 64 for an IPv6 one. -/
def cand (d s : Addr) : Cand :=
  { dst := d, src := some s, srcPrefix := if isIPv4 s then 128 else 64 }

theorem rfc6724_ex1 :
    (sortDest [cand 0x20010db8000100000000000000000001 0x20010db8000100000000000000000002,
        cand (mapped 0xc6336479) (mapped 0xa9fe0d4e)]).map (·.dst) =
      [0x20010db8000100000000000000000001, (mapped 0xc6336479)] := by
  decide +kernel

theorem rfc6724_ex2 :
    (sortDest [cand 0x20010db8000100000000000000000001 0xfe800000000000000000000000000001,
        cand (mapped 0xc6336479) (mapped 0xc6336475)]).map (·.dst) =
      [(mapped 0xc6336479), 0x20010db8000100000000000000000001] := by
  decide +kernel

theorem rfc6724_ex3 :
    (sortDest [cand 0x20010db8000100000000000000000001 0x20010db8000100000000000000000002,
        cand (mapped 0x0a010203) (mapped 0x0a010204)]).map (·.dst) =
      [0x20010db8000100000000000000000001, (mapped 0x0a010203)] := by
  decide +kernel

theorem rfc6724_ex4 :
    (sortDest [cand 0x20010db8000100000000000000000001 0x20010db8000100000000000000000002,
        cand 0xfe800000000000000000000000000001 0xfe800000000000000000000000000002]).map (·.dst) =
      [0xfe800000000000000000000000000001, 0x20010db8000100000000000000000001] := by
  decide +kernel

theorem rfc6724_ex5 :
    (sortDest [{ cand 0x20010db8000100000000000000000001 0x20010db8000300000000000000000001 with
          srcHome := true },
        { cand 0xfe800000000000000000000000000001 0xfe800000000000000000000000000002 with
          srcCareOf := true }]).map (·.dst) =
      [0x20010db8000100000000000000000001, 0xfe800000000000000000000000000001] := by
  decide +kernel

theorem rfc6724_ex6 :
    (sortDest [cand 0x20010db8000100000000000000000001 0x20010db8000100000000000000000002,
        { cand 0xfe800000000000000000000000000001 0xfe800000000000000000000000000002 with
          srcDeprecated := true }]).map (·.dst) =
      [0x20010db8000100000000000000000001, 0xfe800000000000000000000000000001] := by
  decide +kernel

theorem rfc6724_ex7 :
    (sortDest [cand 0x20010db8000100000000000000000001 0x20010db8000100000000000000000002,
        cand 0x20010db83ffe00000000000000000001 0x20010db83f4400000000000000000002]).map (·.dst) =
      [0x20010db8000100000000000000000001, 0x20010db83ffe00000000000000000001] := by
  decide +kernel

theorem rfc6724_ex8 :
    (sortDest [cand 0x2002c633640100000000000000000001 0x2002c633640100000000000000000002,
        cand 0x20010db8000100000000000000000001 0x2002c633640100000000000000000002]).map (·.dst) =
      [0x2002c633640100000000000000000001, 0x20010db8000100000000000000000001] := by
  decide +kernel

theorem rfc6724_ex9 :
    (sortDest [cand 0x2002c633640100000000000000000001 0x2002c633640100000000000000000002,
        cand 0x20010db8000100000000000000000001 0x20010db8000100000000000000000002]).map (·.dst) =
      [0x20010db8000100000000000000000001, 0x2002c633640100000000000000000001] := by
  decide +kernel

/-- `sortDest_sorted` and `sortDest_stable` apply to inputs of more than two candidates: the
destinations of examples 1 and 4 together, `a` (2001:db8:1::1), `b` (198.51.100.121, with a
link-local source) and `c` (fe80::1), are ranked by `rules` as `c`, `a`, `b`, and `sortDest`
returns that order. -/
theorem ranked_example :
    let a := cand 0x20010db8000100000000000000000001 0x20010db8000100000000000000000002
    let b := cand (mapped 0xc6336479) (mapped 0xa9fe0d4e)
    let c := cand 0xfe800000000000000000000000000001 0xfe800000000000000000000000000002
    let key := fun x : Cand => if x = c then 0 else if x = a then 1 else 2
    [a, b, c].Pairwise (fun x y => rules x y = compare (key x) (key y)) ∧
      sortDest [a, b, c] = [c, a, b] := by
  decide +kernel

/-- Rule 4's pair-wise results can form a cycle. Three otherwise equal global destinations whose
sources are just a care-of address (`c`), neither (`n`) and just a home address (`h`): rule 4 ties
`c` with `n` and `n` with `h`, so rule 10 keeps `c` before `n` before `h`, but ranks `h` above `c`.
No order satisfies all three, and no key ranks the list (`rule4_cycle_unranked`), so
`sortDest_sorted` and `sortDest_stable` do not apply; `sortDest` moves `h` to the front, ahead of
`n`. -/
theorem rule4_cycle :
    let c := { cand 0x20010db8000100000000000000000001 0x20010db8000100000000000000000002 with
      srcCareOf := true }
    let n := cand 0x20010db8000200000000000000000001 0x20010db8000200000000000000000002
    let h := { cand 0x20010db8000300000000000000000001 0x20010db8000300000000000000000002 with
      srcHome := true }
    rules c n = .eq ∧ rules n h = .eq ∧ rules c h = .gt ∧ sortDest [c, n, h] = [h, c, n] := by
  decide +kernel

/-- No key ranks `rule4_cycle`'s input. -/
theorem rule4_cycle_unranked :
    let c := { cand 0x20010db8000100000000000000000001 0x20010db8000100000000000000000002 with
      srcCareOf := true }
    let n := cand 0x20010db8000200000000000000000001 0x20010db8000200000000000000000002
    let h := { cand 0x20010db8000300000000000000000001 0x20010db8000300000000000000000002 with
      srcHome := true }
    ∀ key : Cand → Nat, ¬ [c, n, h].Pairwise (fun a b => rules a b = compare (key a) (key b)) :=
  fun key => unranked_of_cycle key rule4_cycle.1 rule4_cycle.2.1 rule4_cycle.2.2.1

/-- Boundary of `mapped`: the largest IPv4 address, `2 ^ 32 - 1` (255.255.255.255), maps to
`::ffff:255.255.255.255`, which is IPv4. -/
theorem mapped_max :
    (mapped ⟨2 ^ 32 - 1, by decide⟩).val = 0xffffffffffff ∧
      isIPv4 (mapped ⟨2 ^ 32 - 1, by decide⟩) = true := by
  decide +kernel

/-- Boundary of `mapped`: `2 ^ 32` is no IPv4 address, since every `Addr4` is below it. Added to
the `0xffff` marker as a raw value, it would carry into the marker and fail `isIPv4`. -/
theorem two_pow_32_excluded :
    (∀ v4 : Addr4, v4.val ≠ 2 ^ 32) ∧ isIPv4 ⟨0xffff * 2 ^ 32 + 2 ^ 32, by decide⟩ = false :=
  ⟨fun v4 => Nat.ne_of_lt v4.isLt, by decide⟩

end Rfc6724Test
