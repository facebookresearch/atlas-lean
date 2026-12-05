/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.MinMax

/-!
# EDNS Client Subnet: tailored answers and their scope (RFC 7871)

An authoritative DNS server that tailors answers to the client's network keeps
a table of address prefixes, each with a location. A query carries an EDNS
Client Subnet (ECS) option (RFC 7871 §6): an address FAMILY (1 for IPv4, 2 for
IPv6), a SOURCE PREFIX-LENGTH and an ADDRESS truncated to that many bits. RFC
7871 §7.2.1 leaves the choice of the tailored answer to the server; this reading
picks the location of the longest table prefix that contains the client's
prefix (COVERAGE.md, reading 5). The response carries a SCOPE PREFIX-LENGTH
saying which network the answer covers (§7.2.1).

Addresses are numbers in one 128-bit space. An IPv4 address `a` is the IPv4-mapped
IPv6 address `::ffff:a` (RFC 4291 §2.5.5.2), so the IPv4 space is the block
`::ffff:0:0/96`, and an IPv4 prefix of length `n` is a 128-bit prefix of length
`96 + n`.

This file states:

* prefixes, containment and the IPv4 block;
* entries, each with a prefix, its family and a location, and when an entry is
  well formed (`Entry.ok`);
* `lpm`: longest-prefix match limited to the query's source length, among the
  well-formed entries of the query's family (a reading of FAMILY, RFC 7871 §6:
  COVERAGE.md reading 1), with theorems that it returns the first longest candidate;
* `matchSpec`: the match for an ECS query;
* `safeScope`: the SCOPE PREFIX-LENGTH of the response, the least length whose
  bits settle membership in every well-formed entry of the query's family
  (COVERAGE.md reading 7), and `scopePfx`, the prefix a scope names (for a scope
  longer than the source length, ADDRESS extended with zero bits: COVERAGE.md
  reading 8);
* `scopeSound`, `noLocSound`: a reading (COVERAGE.md reading 4) of RFC 7871
  §7.2.1's rule that an authoritative server "MUST NOT overlap prefixes", through
  §7.3.1's caching rules, and the theorems that the safe scope satisfies it
  (`scopeSound_safeScope`, `noLocSound_safeScope`).
-/

@[expose] public section

namespace Rfc7871Ecs

/-- The number of addresses in a prefix of length `len`. -/
def size (len : Nat) : Nat := 2 ^ (128 - len)

/-- A prefix: its first address and its length in bits. -/
structure Pfx where
  /-- The first address. -/
  base : Nat
  /-- The length in bits. -/
  len : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A prefix is valid when its length is at most 128, its base is aligned to
its size and it lies in the 128-bit space. -/
def Pfx.Valid (p : Pfx) : Prop :=
  p.len ≤ 128 ∧ p.base % size p.len = 0 ∧ p.base < 2 ^ 128

/-- The prefix contains address `x`. -/
def Pfx.contains (p : Pfx) (x : Nat) : Bool :=
  decide (p.base ≤ x) && decide (x < p.base + size p.len)

/-- The first IPv4-mapped address, `::ffff:0.0.0.0` (`0xffff * 2 ^ 32`). -/
def firstV4 : Nat := 281470681743360

/-- The first address after the IPv4 block, `::1:0:0:0` (`2 ^ 48`). -/
def afterV4 : Nat := 281474976710656

/-- An address is IPv4-mapped. -/
def isV4 (x : Nat) : Bool := decide (firstV4 ≤ x) && decide (x < afterV4)

/-- The prefix is an IPv4 prefix: its base is IPv4-mapped. -/
def Pfx.isV4 (p : Pfx) : Bool := Rfc7871Ecs.isV4 p.base

/-- `x` truncated to its first `len` bits. -/
def truncate (x : Nat) (len : Nat) : Nat := x / size len * size len

/-- A table entry: a prefix, its address family (1 for IPv4, 2 for IPv6) and its location. -/
structure Entry where
  /-- The prefix, in the 128-bit space. -/
  pfx : Pfx
  /-- The family of the prefix: 1 for IPv4, 2 for IPv6. -/
  fam : Nat
  /-- The location, an opaque identifier. -/
  loc : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A map's table, in input order. -/
abbrev Table := List Entry

/-- A well-formed entry: its prefix has length at most 128, is aligned to its size and lies in
the 128-bit space (`Pfx.Valid`); its family is 1 or 2; and an IPv4 entry's prefix lies in the
IPv4-mapped block, at least 96 bits long. -/
def Entry.ok (e : Entry) : Bool :=
  decide (e.pfx.len ≤ 128) && decide (e.pfx.base % size e.pfx.len = 0) &&
    decide (e.pfx.base < 2 ^ 128) &&
    (if e.fam = 1 then e.pfx.isV4 && decide (96 ≤ e.pfx.len) else decide (e.fam = 2))

theorem Entry.ok_valid {e : Entry} (h : e.ok = true) : e.pfx.Valid := by
  simp only [Entry.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

/-- A candidate for `lpm`: a well-formed entry of family `fam`, no longer than `q`, containing
`x`. Malformed entries are never candidates (COVERAGE.md, reading 6). -/
def Candidate (fam x q : Nat) (e : Entry) : Bool :=
  e.ok && decide (e.fam = fam) && decide (e.pfx.len ≤ q) && e.pfx.contains x

/-- Longest-prefix match of address `x` among the candidates: the well-formed entries of family
`fam` no longer than `q` (the family-isolation reading, COVERAGE.md reading 1). It is Mathlib's
`List.argmax` of the prefix length, a left fold that keeps the earlier candidate on a tie
(`lpm_eq_some_iff`). -/
def lpm (t : Table) (fam : Nat) (x : Nat) (q : Nat) : Option Entry :=
  (t.filter (Candidate fam x q)).argmax fun e => e.pfx.len

/-- An ECS option in a query. `addr` is the 128-bit address (IPv4-mapped for
family 1); `src` is SOURCE PREFIX-LENGTH in the family's bits. -/
structure Query where
  /-- FAMILY: 1 for IPv4, 2 for IPv6. -/
  fam : Nat
  /-- ADDRESS, as a 128-bit address. -/
  addr : Nat
  /-- SOURCE PREFIX-LENGTH. -/
  src : Nat
  deriving DecidableEq, Repr

/-- The queries this reading covers: family 1 or 2, a source length within the
family, an address of that family, and no address bits set beyond the source
length. RFC 7871 §6 says ADDRESS "MUST be truncated" and that a server
"SHOULD return FORMERR" when bits past SOURCE PREFIX-LENGTH are set; queries
with such bits are outside this domain, not rejected by it. The incoming SCOPE
PREFIX-LENGTH and the ADDRESS octet count are wire validation and are not part
of `Query`. -/
def Query.WellFormed (q : Query) : Prop :=
  (q.fam = 1 ∧ q.src ≤ 32 ∧ isV4 q.addr = true ∧ truncate q.addr (96 + q.src) = q.addr) ∨
  (q.fam = 2 ∧ q.src ≤ 128 ∧ q.addr < 2 ^ 128 ∧ truncate q.addr q.src = q.addr)

/-- The query's source length in 128-bit space. -/
def Query.bits (q : Query) : Nat := if q.fam = 1 then 96 + q.src else q.src

/-- The match for a query: longest-prefix match on the truncated address,
limited to the source length, among the entries of the query's family. -/
def matchSpec (t : Table) (q : Query) : Option Entry :=
  lpm t q.fam (truncate q.addr q.bits) q.bits

/-- A prefix length `len` of a query's family, in the family's bits. Applied to the matched
entry's length it gives the scope a server would return without deaggregating; that scope is not
always sound (Examples: `q12`). The response's scope is `safeScope`, which is at least this
(`scopeOf_le_safeScope`). -/
def scopeOf (q : Query) (len : Nat) : Nat := if q.fam = 1 then len - 96 else len

/-- RFC 7871 §6: SCOPE PREFIX-LENGTH is a length within the family. -/
def scopeInRange (q : Query) (s : Nat) : Prop := if q.fam = 1 then s ≤ 32 else s ≤ 128

/-- The prefix a response's scope names: the query address truncated to `s`
family bits, as a 128-bit prefix. For `s` longer than the source length, its bits
past the source are ADDRESS's, which a well-formed query sets to zero: it is the
one network of length `s` inside the source prefix that contains ADDRESS, not the
whole source prefix (COVERAGE.md, reading 8). -/
def scopePfx (q : Query) (s : Nat) : Pfx :=
  let len := if q.fam = 1 then 96 + s else s
  ⟨truncate q.addr len, len⟩

/-- The source length `src` of family `fam` in 128-bit space. -/
def famBits (fam src : Nat) : Nat := if fam = 1 then 96 + src else src

/-- The longest source length of family `fam`. -/
def famMax (fam : Nat) : Nat := if fam = 1 then 32 else 128

/-- The first `ℓ` bits of an address settle whether it lies in entry `e`, for the addresses
that agree with `a` on those bits: either all of them are in `e` or none is. That holds when `e`
is no longer than `ℓ`, or when `e`'s base and `a` already differ within their first `ℓ` bits. -/
def settles (a ℓ : Nat) (e : Entry) : Bool :=
  decide (e.pfx.len ≤ ℓ) || decide (truncate a ℓ ≠ truncate e.pfx.base ℓ)

/-- The SCOPE PREFIX-LENGTH of the response to `q` (COVERAGE.md, reading 7): the least length
`s`, in the family's bits, at which the first `famBits q.fam s` bits of the source address settle
membership in every well-formed entry of the query's family (`safeScope_settles`,
`safeScope_least`). When `s` is no longer than the source length, every query whose address lies
in the scope prefix gets the same match, at every source length from `s` up (`safeScope_sound`).

The matched prefix's own length (`scopeOf`) can be unsound when a longer entry lies inside the
match. RFC 7871 §7.2.1: "Because it can't be guaranteed that queries for all longer prefix
lengths would arrive before one that would be answered by the shorter prefix length, an
Authoritative Nameserver MUST NOT overlap prefixes"; one remedy it names is to "Deaggregate the
shorter prefix response into multiple longer prefix responses", with prefix lengths "optimized to
use the minimum necessary to cover the address space". `safeScope` deaggregates per query: on
§7.2.1's example (`1.2.0/20` to A, except `1.2.3/24` to B) it returns the prefixes the RFC lists,
`1.2.0/23`, `1.2.2/24`, `1.2.4/22` and `1.2.8/21` for A and `1.2.3/24` for B (Examples).

The scope can be longer than SOURCE PREFIX-LENGTH. §7.2.1: "A SCOPE PREFIX-LENGTH value longer
than SOURCE PREFIX-LENGTH indicates that the provided prefix length was not specific enough to
select the most appropriate Tailored Response. Future queries for the name within the specified
network SHOULD use the longer SCOPE PREFIX-LENGTH." When SOURCE PREFIX-LENGTH is shorter than the
cache's configured maximum, §7.3.1 then stores "SOURCE PREFIX-LENGTH bits of ADDRESS" and marks
the response "valid only to answer client queries that specify exactly the same SOURCE
PREFIX-LENGTH in their own ECS option" (the second case of `scopeSound`). Re-asked at the longer
length from the network the response names (`scopePfx q s`; for a well-formed query every address
there sends ADDRESS itself), the query gets a scope no longer than its source
(`safeScope_requery`); from another
address of the source prefix, a re-query at that length can need a longer scope still (Examples:
`deeper`). The resolver may keep its shorter length instead: §7.2.1 counts "the amount of
privacy masking the operator wants to provide their users" among the factors, and §11.1 says
Recursive Resolvers "are strongly encouraged to conceal part of the user's IP address by truncating
IPv4 addresses to 24 bits. 56 bits are recommended for IPv6".

Settling is about entries, not locations, so the scope can be longer than needed when a nested
entry has the match's location. -/
def safeScope (t : Table) (q : Query) : Nat :=
  let es := t.filter fun e => e.ok && decide (e.fam = q.fam)
  ((List.range (famMax q.fam + 1)).find? fun s =>
    es.all (settles (truncate q.addr q.bits) (famBits q.fam s))).getD (famMax q.fam)

/-- A reading (COVERAGE.md, reading 4) of RFC 7871 §7.2.1's rule that "an Authoritative
Nameserver MUST NOT overlap prefixes", through §7.3.1's caching rules: a response for `q` with
location `loc` and scope `s` is sound when every query a cache may answer with it gets `loc`.

* `s ≤ q.src`. §7.3.1: "If SCOPE PREFIX-LENGTH is not longer than SOURCE PREFIX-LENGTH, store
  SCOPE PREFIX-LENGTH bits of ADDRESS, and then mark the response as valid for all addresses that
  fall within that range." Every query of the same family whose address lies in the scope prefix,
  at any source length from `s` to the family's maximum, gets `loc`.
* `q.src < s`. §7.3.1: "If SOURCE PREFIX-LENGTH is shorter than the configured maximum and SCOPE
  PREFIX-LENGTH is longer than SOURCE PREFIX-LENGTH, store SOURCE PREFIX-LENGTH bits of ADDRESS,
  and then mark the response as valid only to answer client queries that specify exactly the same
  SOURCE PREFIX-LENGTH in their own ECS option." Every query of the same family at source length
  `q.src` whose address lies in the source prefix gets `loc`. The cache's configured maximum is
  not modeled (COVERAGE.md, reading 4). -/
def scopeSound (t : Table) (q : Query) (loc : Nat) (s : Nat) : Prop :=
  if s ≤ q.src then
    ∀ y src', (scopePfx q s).contains y = true → s ≤ src' → src' ≤ famMax q.fam →
      (matchSpec t ⟨q.fam, truncate y (famBits q.fam src'), src'⟩).map Entry.loc = some loc
  else
    ∀ y, (scopePfx q q.src).contains y = true →
      (matchSpec t ⟨q.fam, truncate y q.bits, q.src⟩).map Entry.loc = some loc

/-- The same reading for a response with no location: no query that a cache may answer with it
gets a location. -/
def noLocSound (t : Table) (q : Query) (s : Nat) : Prop :=
  if s ≤ q.src then
    ∀ y src', (scopePfx q s).contains y = true → s ≤ src' → src' ≤ famMax q.fam →
      matchSpec t ⟨q.fam, truncate y (famBits q.fam src'), src'⟩ = none
  else
    ∀ y, (scopePfx q q.src).contains y = true →
      matchSpec t ⟨q.fam, truncate y q.bits, q.src⟩ = none

/-! ### Arithmetic of prefixes -/

theorem size_pos (len : Nat) : 0 < size len := Nat.two_pow_pos _

/-- A longer prefix's size divides a shorter one's. -/
theorem size_dvd {ℓ L : Nat} (h : ℓ ≤ L) : size L ∣ size ℓ :=
  Nat.pow_dvd_pow 2 (by omega)

/-- Truncating to `L` bits and then to `ℓ ≤ L` bits truncates to `ℓ` bits. -/
theorem truncate_truncate {x ℓ L : Nat} (h : ℓ ≤ L) :
    truncate (truncate x L) ℓ = truncate x ℓ := by
  obtain ⟨k, hk⟩ := size_dvd h
  simp only [truncate]
  rw [hk, ← Nat.div_div_eq_div_mul (x / size L * size L), Nat.mul_div_cancel _ (size_pos L),
    Nat.div_div_eq_div_mul]

/-- Truncating to `L ≥ B` bits keeps an address already truncated to `B` bits. -/
theorem truncate_truncate_of_le {x B L : Nat} (h : B ≤ L) :
    truncate (truncate x B) L = truncate x B := by
  obtain ⟨k, hk⟩ := size_dvd h
  simp only [truncate]
  rw [hk, show x / (size L * k) * (size L * k) = x / (size L * k) * k * size L by
      rw [Nat.mul_comm (size L) k, Nat.mul_assoc],
    Nat.mul_div_cancel _ (size_pos L)]

/-- An aligned prefix contains exactly the addresses whose truncation to its length is its
base. -/
theorem Pfx.contains_iff {p : Pfx} {x : Nat} (h : p.base % size p.len = 0) :
    p.contains x = true ↔ truncate x p.len = p.base := by
  have hs := size_pos p.len
  have hb : p.base / size p.len * size p.len = p.base :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  simp only [Pfx.contains, Bool.and_eq_true, decide_eq_true_eq, truncate]
  constructor
  · rintro ⟨h1, h2⟩
    rw [Nat.div_eq_of_lt_le (k := p.base / size p.len) (by rw [hb]; exact h1)
      (by rw [Nat.succ_mul, hb]; exact h2), hb]
  · intro h'
    rw [← h']
    exact ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hs⟩

theorem scopePfx_eq (q : Query) (s : Nat) :
    scopePfx q s = ⟨truncate q.addr (famBits q.fam s), famBits q.fam s⟩ := rfl

/-- An address lies in a scope prefix exactly when it agrees with the query address on the
scope's bits. -/
theorem contains_scopePfx {q : Query} {s y : Nat} :
    (scopePfx q s).contains y = true ↔
      truncate y (famBits q.fam s) = truncate q.addr (famBits q.fam s) := by
  rw [scopePfx_eq, Pfx.contains_iff (by simp only [truncate]; exact Nat.mul_mod_left _ _)]

theorem famBits_mono {fam s s' : Nat} (h : s ≤ s') : famBits fam s ≤ famBits fam s' := by
  unfold famBits; split <;> omega

theorem famBits_famMax (fam : Nat) : famBits fam (famMax fam) = 128 := by
  unfold famBits famMax; split <;> rfl

theorem Query.bits_eq (q : Query) : q.bits = famBits q.fam q.src := rfl

/-! ### The match -/

/-- `lpm` returns a candidate from the table, and no candidate is longer (Mathlib's
`List.argmax_mem` and `List.le_of_mem_argmax`). -/
theorem lpm_spec {t : Table} {fam x q : Nat} {e : Entry}
    (h : lpm t fam x q = some e) :
    e ∈ t ∧ Candidate fam x q e = true ∧
      ∀ f ∈ t, Candidate fam x q f = true → f.pfx.len ≤ e.pfx.len := by
  have h' : (t.filter (Candidate fam x q)).argmax (fun f : Entry => f.pfx.len) = some e := h
  have hmem := List.argmax_mem h'
  rw [List.mem_filter] at hmem
  exact ⟨hmem.1, hmem.2, fun f hf hc =>
    List.le_of_mem_argmax (f := fun g : Entry => g.pfx.len) (List.mem_filter.2 ⟨hf, hc⟩) h'⟩

/-- The tie rule: `lpm` returns the first longest candidate. It is a candidate, no candidate is
longer, and it comes no later in the candidate list than any candidate as long as it (Mathlib's
`List.argmax_eq_some_iff`). -/
theorem lpm_eq_some_iff {t : Table} {fam x q : Nat} {e : Entry} :
    lpm t fam x q = some e ↔ e ∈ t.filter (Candidate fam x q) ∧
      (∀ f ∈ t.filter (Candidate fam x q), f.pfx.len ≤ e.pfx.len) ∧
      ∀ f ∈ t.filter (Candidate fam x q), e.pfx.len ≤ f.pfx.len →
        (t.filter (Candidate fam x q)).idxOf e ≤ (t.filter (Candidate fam x q)).idxOf f := by
  unfold lpm
  exact List.argmax_eq_some_iff

/-- `lpm` finds nothing exactly when the table has no candidate (Mathlib's
`List.argmax_eq_none`). -/
theorem lpm_eq_none {t : Table} {fam x q : Nat} :
    lpm t fam x q = none ↔ ∀ e ∈ t, Candidate fam x q e = false := by
  unfold lpm
  rw [List.argmax_eq_none, List.filter_eq_nil_iff]
  simp only [Bool.not_eq_true]

/-- The match for a query is a well-formed entry of the query's family. -/
theorem matchSpec_ok {t : Table} {q : Query} {e : Entry} (h : matchSpec t q = some e) :
    e.ok = true ∧ e.fam = q.fam := by
  obtain ⟨-, hc, -⟩ := lpm_spec h
  simp only [Candidate, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1.1.1, hc.1.1.2⟩

/-- A query at the same source length whose address lies in the source prefix gets the same
match. -/
theorem matchSpec_source {t : Table} {q : Query} {y : Nat}
    (hy : (scopePfx q q.src).contains y = true) :
    matchSpec t ⟨q.fam, truncate y q.bits, q.src⟩ = matchSpec t q := by
  rw [contains_scopePfx, ← Query.bits_eq] at hy
  simp only [matchSpec, Query.bits_eq] at hy ⊢
  rw [truncate_truncate (Nat.le_refl _), hy]

/-! ### The safe scope -/

/-- The safe scope is a length within the family, settles every well-formed entry of the query's
family, and every shorter length leaves one of them unsettled. -/
theorem safeScope_spec (t : Table) (q : Query) :
    safeScope t q ≤ famMax q.fam ∧
      (∀ e ∈ t, e.ok = true → e.fam = q.fam →
        settles (truncate q.addr q.bits) (famBits q.fam (safeScope t q)) e = true) ∧
      ∀ s < safeScope t q, ∃ e ∈ t, e.ok = true ∧ e.fam = q.fam ∧
        settles (truncate q.addr q.bits) (famBits q.fam s) e = false := by
  have hall : ∀ s, ((t.filter fun e => e.ok && decide (e.fam = q.fam)).all
      (settles (truncate q.addr q.bits) (famBits q.fam s)) = true ↔
      ∀ e ∈ t, e.ok = true → e.fam = q.fam →
        settles (truncate q.addr q.bits) (famBits q.fam s) e = true) := by
    intro s
    simp only [List.all_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, and_imp]
  have htop : ∀ e ∈ t, e.ok = true → e.fam = q.fam →
      settles (truncate q.addr q.bits) (famBits q.fam (famMax q.fam)) e = true := by
    intro e _ hok _
    simp [settles, famBits_famMax, (Entry.ok_valid hok).1]
  unfold safeScope
  simp only
  cases h : (List.range (famMax q.fam + 1)).find? fun s =>
      (t.filter fun e => e.ok && decide (e.fam = q.fam)).all
        (settles (truncate q.addr q.bits) (famBits q.fam s)) with
  | none =>
    rw [List.find?_range_eq_none] at h
    have := h (famMax q.fam) (Nat.lt_succ_self _)
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hall] at this
    exact absurd htop this
  | some s =>
    rw [List.find?_range_eq_some] at h
    obtain ⟨hs, hmem, hlt⟩ := h
    refine ⟨Nat.lt_succ_iff.1 (List.mem_range.1 hmem), (hall s).1 hs, fun j hj => ?_⟩
    have := hlt j hj
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hall] at this
    simp only [not_forall, Bool.not_eq_true] at this
    obtain ⟨e, he, hok, hf, hse⟩ := this
    exact ⟨e, he, hok, hf, hse⟩

theorem safeScope_le_famMax (t : Table) (q : Query) : safeScope t q ≤ famMax q.fam :=
  (safeScope_spec t q).1

/-- RFC 7871 §6: the safe scope is a SCOPE PREFIX-LENGTH within the family. -/
theorem safeScope_inRange (t : Table) (q : Query) : scopeInRange q (safeScope t q) := by
  have := safeScope_le_famMax t q
  unfold scopeInRange; unfold famMax at this; split <;> simp_all

/-- The safe scope settles every well-formed entry of the query's family. -/
theorem safeScope_settles {t : Table} {q : Query} {e : Entry} (he : e ∈ t) (hok : e.ok = true)
    (hf : e.fam = q.fam) :
    settles (truncate q.addr q.bits) (famBits q.fam (safeScope t q)) e = true :=
  (safeScope_spec t q).2.1 e he hok hf

/-- The safe scope is the least length that settles them: a shorter one leaves a well-formed
entry of the query's family unsettled. -/
theorem safeScope_least {t : Table} {q : Query} {s : Nat} (hs : s < safeScope t q) :
    ∃ e ∈ t, e.ok = true ∧ e.fam = q.fam ∧
      settles (truncate q.addr q.bits) (famBits q.fam s) e = false :=
  (safeScope_spec t q).2.2 s hs

/-- A length that settles every well-formed entry of the query's family bounds the safe scope. -/
theorem safeScope_le_of {t : Table} {q : Query} {s : Nat}
    (h : ∀ e ∈ t, e.ok = true → e.fam = q.fam →
      settles (truncate q.addr q.bits) (famBits q.fam s) e = true) :
    safeScope t q ≤ s := by
  refine Nat.le_of_not_lt fun hs => ?_
  obtain ⟨e, he, hok, hf, hse⟩ := safeScope_least hs
  simp [h e he hok hf] at hse

/-- Candidacy at `z` and `a` agrees on every entry when the well-formed entries of family `fam`
are settled at `L` for `a`, `z` agrees with `a` on its first `L` bits, and both source lengths are
at least `L`. -/
theorem candidate_eq_of_settles {t : Table} {fam a z B B' L : Nat}
    (hset : ∀ e ∈ t, e.ok = true → e.fam = fam → settles a L e = true)
    (hLB : L ≤ B) (hLB' : L ≤ B') (hz : truncate z L = truncate a L) :
    ∀ e ∈ t, Candidate fam z B' e = Candidate fam a B e := by
  intro e he
  by_cases hok : e.ok = true
  · by_cases hf : e.fam = fam
    · have hal := (Entry.ok_valid hok).2.1
      have hs := hset e he hok hf
      simp only [settles, Bool.or_eq_true, decide_eq_true_eq] at hs
      simp only [Candidate, hok, hf, decide_true, Bool.true_and]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Pfx.contains_iff hal]
      by_cases hl : e.pfx.len ≤ L
      · have : truncate z e.pfx.len = truncate a e.pfx.len := by
          rw [← truncate_truncate hl, hz, truncate_truncate hl]
        rw [this]
        exact ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
      · have hne := hs.resolve_left hl
        have hle : L ≤ e.pfx.len := by omega
        constructor
        · rintro ⟨-, h⟩
          exact absurd (by rw [← hz, ← truncate_truncate hle, h]) hne
        · rintro ⟨-, h⟩
          exact absurd (by rw [← truncate_truncate hle, h]) hne
    · simp [Candidate, hf]
  · simp [Candidate, Bool.eq_false_iff.2 hok]

/-- Main theorem. When the safe scope `s` is no longer than the query's source length, every
query of the same family whose address lies in the scope prefix gets the same match as `q`, at
every source length from `s` up. -/
theorem safeScope_sound {t : Table} {q : Query} (hs : safeScope t q ≤ q.src) {y src' : Nat}
    (hy : (scopePfx q (safeScope t q)).contains y = true) (hsrc : safeScope t q ≤ src') :
    matchSpec t ⟨q.fam, truncate y (famBits q.fam src'), src'⟩ = matchSpec t q := by
  have hLB : famBits q.fam (safeScope t q) ≤ q.bits := by
    rw [Query.bits_eq]; exact famBits_mono hs
  have hLB' : famBits q.fam (safeScope t q) ≤ famBits q.fam src' := famBits_mono hsrc
  rw [contains_scopePfx] at hy
  have hz : truncate (truncate (truncate y (famBits q.fam src')) (famBits q.fam src'))
      (famBits q.fam (safeScope t q)) =
      truncate (truncate q.addr q.bits) (famBits q.fam (safeScope t q)) := by
    rw [truncate_truncate (Nat.le_refl _), truncate_truncate hLB', truncate_truncate hLB, hy]
  change lpm t q.fam (truncate (truncate y (famBits q.fam src')) (famBits q.fam src'))
      (famBits q.fam src') = lpm t q.fam (truncate q.addr q.bits) q.bits
  unfold lpm
  congr 1
  exact List.filter_congr
    (candidate_eq_of_settles (fun e he hok hf => safeScope_settles he hok hf) hLB hLB' hz)

/-- The response with location `loc` and the safe scope is sound (`scopeSound`). -/
theorem scopeSound_safeScope {t : Table} {q : Query} {loc : Nat}
    (h : (matchSpec t q).map Entry.loc = some loc) : scopeSound t q loc (safeScope t q) := by
  unfold scopeSound
  split
  · intro y src' hy hsrc _
    rw [safeScope_sound ‹_› hy hsrc]; exact h
  · intro y hy
    rw [matchSpec_source hy]; exact h

/-- The response with no location and the safe scope is sound (`noLocSound`). -/
theorem noLocSound_safeScope {t : Table} {q : Query} (h : matchSpec t q = none) :
    noLocSound t q (safeScope t q) := by
  unfold noLocSound
  split
  · intro y src' hy hsrc _
    rw [safeScope_sound ‹_› hy hsrc]; exact h
  · intro y hy
    rw [matchSpec_source hy]; exact h

/-- A well-formed query's address has no bits set past its source length. -/
theorem Query.WellFormed.truncate_addr {q : Query} (hq : q.WellFormed) :
    truncate q.addr q.bits = q.addr := by
  rcases hq with ⟨h1, -, -, h⟩ | ⟨h2, -, -, h⟩
  · rw [Query.bits, ite_eq_left h1]; exact h
  · rw [Query.bits, ite_eq_right (by omega)]; exact h

/-- §7.2.1: after a scope longer than the source length, "Future queries for the name within the
specified network SHOULD use the longer SCOPE PREFIX-LENGTH". For a well-formed query this covers
the network the response names, `scopePfx q s` (ADDRESS extended with zero bits to the scope's
length): a query from any of its addresses at SOURCE PREFIX-LENGTH `s`, which carries ADDRESS
itself, gets a safe scope no longer than `s`, so `safeScope_sound` covers its response. It says
nothing about the rest of the source prefix: §7.3.1 reuses the original response there only "to
answer client queries that specify exactly the same SOURCE PREFIX-LENGTH", and a re-query at
length `s` from another address can need a longer scope (Examples: `deeper`). -/
theorem safeScope_requery {t : Table} {q : Query} (hq : q.WellFormed) (h : q.src < safeScope t q)
    {y : Nat} (hy : (scopePfx q (safeScope t q)).contains y = true) :
    safeScope t ⟨q.fam, truncate y (famBits q.fam (safeScope t q)), safeScope t q⟩ ≤
      safeScope t q := by
  have hB : q.bits ≤ famBits q.fam (safeScope t q) := by
    rw [Query.bits_eq]; exact famBits_mono (Nat.le_of_lt h)
  have ha : truncate q.addr (famBits q.fam (safeScope t q)) = truncate q.addr q.bits := by
    conv_lhs => rw [← hq.truncate_addr]
    exact truncate_truncate_of_le hB
  rw [contains_scopePfx] at hy
  apply safeScope_le_of
  intro e he hok hf
  change settles (truncate (truncate y (famBits q.fam (safeScope t q)))
    (famBits q.fam (safeScope t q))) (famBits q.fam (safeScope t q)) e = true
  rw [truncate_truncate (Nat.le_refl _), hy, ha]
  exact safeScope_settles he hok hf

/-- The safe scope is at least the matched entry's length in the family's bits. -/
theorem scopeOf_le_safeScope {t : Table} {q : Query} {e : Entry} (h : matchSpec t q = some e) :
    scopeOf q e.pfx.len ≤ safeScope t q := by
  obtain ⟨he, hc, -⟩ := lpm_spec h
  simp only [Candidate, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hok, hf⟩, -⟩, hx⟩ := hc
  rw [Pfx.contains_iff (Entry.ok_valid hok).2.1] at hx
  have hs := safeScope_settles he hok hf
  simp only [settles, Bool.or_eq_true, decide_eq_true_eq] at hs
  have hl : e.pfx.len ≤ famBits q.fam (safeScope t q) := by
    refine hs.elim id fun hne => Nat.le_of_not_lt fun hlt => hne ?_
    rw [← truncate_truncate (Nat.le_of_lt hlt), hx]
  by_cases h1 : q.fam = 1 <;> simp only [scopeOf, famBits, h1, ↓reduceIte] at hl ⊢ <;>
    omega

/-- A well-formed entry of the query's family that is longer than the match and nested in it makes
the safe scope longer than the match: the match's length does not settle that entry. -/
theorem scopeOf_lt_safeScope {t : Table} {q : Query} {e f : Entry} (h : matchSpec t q = some e)
    (hf : f ∈ t) (hok : f.ok = true) (hfam : f.fam = q.fam) (hlen : e.pfx.len < f.pfx.len)
    (hin : truncate f.pfx.base e.pfx.len = e.pfx.base) :
    scopeOf q e.pfx.len < safeScope t q := by
  obtain ⟨-, hc, -⟩ := lpm_spec h
  simp only [Candidate, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨heok, hefam⟩, -⟩, hx⟩ := hc
  rw [Pfx.contains_iff (Entry.ok_valid heok).2.1] at hx
  have h96 : q.fam = 1 → 96 ≤ e.pfx.len := by
    intro h1
    have := heok
    simp only [Entry.ok, hefam, h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.2.2
  refine Nat.lt_of_not_le fun hle => ?_
  have hL : famBits q.fam (safeScope t q) ≤ e.pfx.len := by
    by_cases h1 : q.fam = 1 <;> simp only [scopeOf, famBits, h1, ↓reduceIte] at hle ⊢
    · have := h96 h1; omega
    · exact hle
  have hs := safeScope_settles hf hok hfam
  simp only [settles, Bool.or_eq_true, decide_eq_true_eq] at hs
  rcases hs with hs | hs
  · omega
  · apply hs
    rw [← truncate_truncate hL, hx, ← hin, truncate_truncate hL]

end Rfc7871Ecs
