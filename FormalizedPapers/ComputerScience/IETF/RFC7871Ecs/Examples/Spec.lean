/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC7871Ecs.Spec

/-!
# Examples

A table with nested IPv4 prefixes, the IPv6 default `::/0` and an IPv6 prefix; matches for ECS
queries of both families at several source lengths, family isolation, ties, and scopes: the safe
scope, the matched-length scope it replaces where that one is unsound, scopes longer than the source
with the re-query `safeScope_requery` covers and one it does not, and RFC 7871 §7.2.1's
deaggregation example.
-/

namespace Rfc7871Ecs.Examples

open Rfc7871Ecs

/-- The 128-bit form of the IPv4 address `a.b.c.d` (IPv4-mapped, RFC 4291 §2.5.5.2). -/
def v4 (a b c d : Nat) : Nat := firstV4 + ((a * 256 + b) * 256 + c) * 256 + d

/-- The IPv6 address whose first 32 bits are `hi` and the rest zero. -/
def v6 (hi : Nat) : Nat := hi * 2 ^ 96

/-- IPv4 `10.0.0.0/8` at location 1 and `10.1.0.0/16` at 2; IPv6 `::/0` at 3 and
`2001:db8::/32` at 4. -/
def table : Table :=
  [⟨⟨v4 10 0 0 0, 96 + 8⟩, 1, 1⟩, ⟨⟨v4 10 1 0 0, 96 + 16⟩, 1, 2⟩, ⟨⟨0, 0⟩, 2, 3⟩,
    ⟨⟨v6 0x20010db8, 32⟩, 2, 4⟩]

example : ∀ e ∈ table, e.ok = true := by decide

/-- An IPv4 /24 inside `10.1.0.0/16`: it matches the /16. Nothing longer lies inside the /16, so
the safe scope is the matched length, 16. -/
def q24 : Query := ⟨1, v4 10 1 2 0, 24⟩
example : (matchSpec table q24).map Entry.loc = some 2 := by decide
example : (matchSpec table q24).map (fun e => scopeOf q24 e.pfx.len) = some 16 := by decide
example : safeScope table q24 = 16 := by decide
example : scopePfx q24 16 = ⟨v4 10 1 0 0, 96 + 16⟩ := by decide
example : scopeSound table q24 2 16 := by
  have h : safeScope table q24 = 16 := by decide
  exact h ▸ scopeSound_safeScope (by decide)

/-- `10.0.0.0/12`: the /16 is longer than the client prefix, so the /8 matches. The /8's length
is not a sound scope: `10.1.0.0` lies in `10.0.0.0/8` and at source length 16 matches the /16
(location 2). The safe scope is 16, longer than the source length: 12 bits do not settle the /16
(§7.2.1), and the response is cached only for source length 12 (§7.3.1). -/
def q12 : Query := ⟨1, v4 10 0 0 0, 12⟩
example : q12.WellFormed := by unfold Query.WellFormed; decide
example : (matchSpec table q12).map Entry.loc = some 1 := by decide
example : (matchSpec table q12).map (fun e => scopeOf q12 e.pfx.len) = some 8 := by decide
example : ¬ scopeSound table q12 1 8 := by
  rw [scopeSound, ite_eq_left (by decide)]
  intro h
  exact absurd (h (v4 10 1 0 0) 16 (by decide) (by decide) (by decide)) (by decide)
example : safeScope table q12 = 16 := by decide
example : scopeSound table q12 1 16 := by
  have h : safeScope table q12 = 16 := by decide
  exact h ▸ scopeSound_safeScope (by decide)

-- Re-asked at source length 16 (§7.2.1), the query gets scope 16, no longer than its source.
example : safeScope table ⟨1, v4 10 0 0 0, 16⟩ = 16 := by decide

/-- `10.0.0.0/8` at location 1 and `10.1.128.0/17` at 2. -/
def deeper : Table := [⟨⟨v4 10 0 0 0, 96 + 8⟩, 1, 1⟩, ⟨⟨v4 10 1 128 0, 96 + 17⟩, 1, 2⟩]

example : ∀ e ∈ deeper, e.ok = true := by decide

-- `q12` matches the /8 with scope 16: `10.0.0.0/16` excludes the /17. Its re-query at source
-- length 16 from that network gets scope 16 (`safeScope_requery`).
example : (matchSpec deeper q12).map Entry.loc = some 1 := by decide
example : safeScope deeper q12 = 16 := by decide
example : safeScope deeper ⟨1, v4 10 0 0 0, 16⟩ = 16 := by decide

-- `10.1.0.0` lies in `q12`'s source prefix but not in `scopePfx q12 16`, the network the response
-- names, and its re-query at source length 16 needs scope 17: `safeScope_requery` does not extend
-- to the whole source prefix.
example : (scopePfx q12 12).contains (v4 10 1 0 0) = true := by decide
example : (scopePfx q12 16).contains (v4 10 1 0 0) = false := by decide
example : (⟨1, v4 10 1 0 0, 16⟩ : Query).WellFormed := by unfold Query.WellFormed; decide
example : ¬ safeScope deeper ⟨1, v4 10 1 0 0, 16⟩ ≤ 16 := by decide
example : safeScope deeper ⟨1, v4 10 1 0 0, 16⟩ = 17 := by decide

-- The response to `q12` is still sound: §7.3.1 reuses it only at source length 12.
example : scopeSound deeper q12 1 16 := by
  have h : safeScope deeper q12 = 16 := by decide
  exact h ▸ scopeSound_safeScope (by decide)

/-- `10.0.0.0/8` at location 1 and `10.0.0.0/16` at 5: the /16 contains `q12`'s address. -/
def nested : Table := [⟨⟨v4 10 0 0 0, 96 + 8⟩, 1, 1⟩, ⟨⟨v4 10 0 0 0, 96 + 16⟩, 1, 5⟩]

-- `q12` still matches the /8, but no scope up to its source length 12 is sound: its own address
-- matches the /16 at source length 16. The safe scope is 16.
example : (matchSpec nested q12).map Entry.loc = some 1 := by decide
example : ¬ scopeSound nested q12 1 12 := by
  rw [scopeSound, ite_eq_left (by decide)]
  intro h
  exact absurd (h (v4 10 0 0 0) 16 (by decide) (by decide) (by decide)) (by decide)
example : safeScope nested q12 = 16 := by decide

/-- RFC 7871 §7.2.1's deaggregation example: "the Tailored Response for 1.2.0/20 is A but there is
one exception of 1.2.3/24 for B" (A is location 1, B is 2). -/
def rfcTable : Table := [⟨⟨v4 1 2 0 0, 96 + 20⟩, 1, 1⟩, ⟨⟨v4 1 2 3 0, 96 + 24⟩, 1, 2⟩]

example : ∀ e ∈ rfcTable, e.ok = true := by decide

-- §7.2.1: "the Authoritative Nameserver would need to provide Tailored Responses for 1.2.0/23,
-- 1.2.2/24, 1.2.4/22, and 1.2.8/21 all pointing to A, and 1.2.3/24 to B". The location and safe
-- scope of a /24 query at addresses in each of those networks.
example : [v4 1 2 0 0, v4 1 2 1 0, v4 1 2 2 0, v4 1 2 3 0, v4 1 2 4 0, v4 1 2 7 0, v4 1 2 8 0,
    v4 1 2 15 0].map (fun a => ((matchSpec rfcTable ⟨1, a, 24⟩).map Entry.loc,
      safeScope rfcTable ⟨1, a, 24⟩)) =
    [(some 1, 23), (some 1, 23), (some 1, 24), (some 2, 24), (some 1, 22), (some 1, 22),
      (some 1, 21), (some 1, 21)] := by decide

-- At source length 22, `1.2.0.0` needs scope 23, longer than its source.
example : safeScope rfcTable ⟨1, v4 1 2 0 0, 22⟩ = 23 := by decide

-- An IPv4 query outside every IPv4 prefix matches nothing: `::/0` is not an IPv4 location. Its
-- safe scope is 1: no IPv4 entry lies in `128.0.0.0/1`.
example : matchSpec table ⟨1, v4 192 0 2 0, 24⟩ = none := by decide
example : safeScope table ⟨1, v4 192 0 2 0, 24⟩ = 1 := by decide
example : noLocSound table ⟨1, v4 192 0 2 0, 24⟩ 1 := by
  have h : safeScope table ⟨1, v4 192 0 2 0, 24⟩ = 1 := by decide
  exact h ▸ noLocSound_safeScope (by decide)

-- IPv6 queries: the /32 inside `::/0`, and `::/0` alone outside it or above the source length.
example : (matchSpec table ⟨2, v6 0x20010db8 + 2 ^ 80, 48⟩).map Entry.loc = some 4 := by decide
example : safeScope table ⟨2, v6 0x20010db8 + 2 ^ 80, 48⟩ = 32 := by decide
example : (matchSpec table ⟨2, v6 0x20010db9, 32⟩).map Entry.loc = some 3 := by decide
-- `::/0` matches, but the scope is 32, not 0: `2001:db9::/32` excludes `2001:db8::/32`.
example : safeScope table ⟨2, v6 0x20010db9, 32⟩ = 32 := by decide
example : (⟨2, v6 0x20010000, 16⟩ : Query).WellFormed := by unfold Query.WellFormed; decide
example : (matchSpec table ⟨2, v6 0x20010000, 16⟩).map Entry.loc = some 3 := by decide
-- `2001::/16` contains `2001:db8::/32`; 21 bits separate `2001::` from it.
example : safeScope table ⟨2, v6 0x20010000, 16⟩ = 21 := by decide

-- A family-2 query for an IPv4-mapped address is IPv6: it matches `::/0`, not the IPv4 entries,
-- and the IPv4 entries do not narrow its scope.
example : (⟨2, v4 10 1 2 0, 128⟩ : Query).WellFormed := by unfold Query.WellFormed; decide
example : (matchSpec table ⟨2, v4 10 1 2 0, 128⟩).map Entry.loc = some 3 := by decide
example : safeScope table ⟨2, v4 10 1 2 0, 128⟩ = 3 := by decide

-- A malformed entry (here a /95 that crosses out of the IPv4 block) is never a candidate.
example : (⟨⟨firstV4, 95⟩, 1, 9⟩ : Entry).ok = false := by decide
example : (matchSpec (⟨⟨firstV4, 95⟩, 1, 9⟩ :: table) ⟨1, firstV4, 0⟩).map Entry.loc = none := by
  decide

-- On a tie the earlier entry wins.
example : (lpm [⟨⟨v4 10 0 0 0, 104⟩, 1, 7⟩, ⟨⟨v4 10 0 0 0, 104⟩, 1, 9⟩] 1 (v4 10 2 3 4) 128).map
    Entry.loc = some 7 := by decide

-- A query with address bits past its source length is outside `Query.WellFormed`.
example : ¬ (⟨1, v4 10 1 2 3, 24⟩ : Query).WellFormed := by unfold Query.WellFormed; decide

end Rfc7871Ecs.Examples
