/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Spec
import FormalizedPapers.ComputerScience.IETF.RFC1034Dns.Model

/-!
Relation between the FBDNS model and the RFC reference: walks towards the root, the bridge from
database rows to zone records, `IsAuthoritative`, and the label loop of `FindAnswer`.
-/

namespace Dns

/-! ### Walks towards the root -/

private theorem ne_cons_of_suffix {c t : Name} {l : Label} (h : c <:+ t) : c ≠ l :: t := by
  intro e; have := h.length_le; rw [e] at this; simp at this; omega

/-- `nearest` returns the longest ancestor-or-self satisfying the predicate. -/
theorem nearest_spec {p : Name → Bool} : ∀ {q c : Name}, nearest p q = some c →
    c <:+ q ∧ p c = true ∧ ∀ b, b <:+ q → c <:+ b → b ≠ c → p b = false
  | [], c, h => by
    simp only [nearest] at h; split at h <;> simp_all
  | l :: t, c, h => by
    simp only [nearest] at h
    split at h
    · cases h
      refine ⟨List.suffix_refl _, by assumption, fun b hb hcb hne => ?_⟩
      exact absurd (hb.eq_of_length (Nat.le_antisymm hb.length_le hcb.length_le)) hne
    · obtain ⟨h1, h2, h3⟩ := nearest_spec h
      refine ⟨h1.trans (List.suffix_cons _ _), h2, fun b hb hcb hne => ?_⟩
      rcases List.suffix_cons_iff.mp hb with rfl | hb'
      · simpa using ‹¬p (l :: t) = true›
      · exact h3 b hb' hcb hne

theorem nearest_none {p : Name → Bool} : ∀ {q : Name}, nearest p q = none →
    ∀ b, b <:+ q → p b = false
  | [], h, b, hb => by
    simp only [nearest] at h; rw [List.suffix_nil.mp hb]; split at h <;> simp_all
  | l :: t, h, b, hb => by
    simp only [nearest] at h; split at h
    · cases h
    · rcases List.suffix_cons_iff.mp hb with rfl | hb'
      · simpa using ‹¬p (l :: t) = true›
      · exact nearest_none h b hb'

theorem nearest_eq {p : Name → Bool} : ∀ {q c : Name}, c <:+ q → p c = true →
    (∀ b, b <:+ q → c <:+ b → b ≠ c → p b = false) → nearest p q = some c
  | [], c, hc, hp, _ => by rw [List.suffix_nil.mp hc] at hp ⊢; simp [nearest, hp]
  | l :: t, c, hc, hp, hb => by
    rcases List.suffix_cons_iff.mp hc with rfl | hc'
    · simp [nearest, hp]
    · have hne := ne_cons_of_suffix (l := l) hc'
      have : p (l :: t) = false := hb _ (List.suffix_refl _) hc (Ne.symm hne)
      simp only [nearest, this]
      exact nearest_eq hc' hp fun b h1 h2 h3 => hb b (h1.trans (List.suffix_cons _ _)) h2 h3

/-- Strengthening the predicate keeps a negative walk negative. -/
private theorem nearest_none_mono {p p' : Name → Bool} (hpp : ∀ n, p n = true → p' n = true) :
    ∀ {q : Name}, nearest p' q = none → nearest p q = none
  | [], h => by
    simp only [nearest] at h ⊢; split at h; cases h
    split
    · exact absurd (hpp _ ‹_›) ‹_›
    · rfl
  | l :: t, h => by
    simp only [nearest] at h ⊢; split at h; cases h
    split
    · exact absurd (hpp _ ‹_›) ‹_›
    · exact nearest_none_mono hpp h

private theorem filter_nil_iff {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.filter p = [] ↔ ∀ a, a ∈ l → ¬p a = true
  | [] => by simp
  | a :: l => by
    rw [List.filter_cons]
    by_cases h : p a = true
    · simp only [h, ↓reduceIte]
      exact ⟨fun e => (by cases e), fun hl => absurd h (hl a (List.mem_cons_self ..))⟩
    · simp only [h, Bool.false_eq_true, ite_false]
      rw [filter_nil_iff (l := l)]
      exact ⟨fun hl b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ h) (hl b),
        fun hl b hb => hl b (List.mem_cons_of_mem _ hb)⟩

private theorem eq_nil_of_forall {α : Type} : ∀ {l : List α}, (∀ a, a ∈ l → False) → l = []
  | [], _ => rfl
  | a :: _, h => (h a (List.mem_cons_self ..)).elim

private theorem any_congr' {α : Type} {l : List α} {p p' : α → Bool}
    (h : ∀ x ∈ l, p x = p' x) : l.any p = l.any p' := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-! ### Rows and records -/

/-- The data-compiler invariants and zone well-formedness the conformance theorems assume. -/
structure ZoneOk (s : Store) (loc : LocId) : Prop where
  /-- No plain row visible from `loc` has a key starting with `*`. Compiled data breaks this with
  a `*.` owner on a line without `getdom` (MX, SRV, SOA, NS, PTR, generic) or with the root
  asterisk `*` (`compileRR_plainKey`, `DnsTest.wildcard_mx_not_synthesized`,
  `DnsTest.root_asterisk`). -/
  plainKeys : ∀ r ∈ view s loc, r.wild = false → r.key.head? ≠ some star
  /-- No wildcard row has SOA or NS records. Compiled data never has one (`compileRR_noWildCut`):
  only `getdom` lines mark wildcards. -/
  noWildCut : ∀ r ∈ view s loc, r.wild = true → r.rtype ≠ RRType.NS ∧ r.rtype ≠ RRType.SOA
  /-- A zone apex has NS records (RFC 1034 §4.2.1). -/
  apexHasNs : ∀ n, isApex (zoneOf s loc) n = true → isCut (zoneOf s loc) n = true
  /-- NS records belong to a held zone. -/
  cutInZone : ∀ n, isCut (zoneOf s loc) n = true → (nearest (isApex (zoneOf s loc)) n).isSome
  /-- Below a delegation there are no further cuts unless a held zone intervenes. -/
  delegationTop : ∀ l t p, isCut (zoneOf s loc) (l :: t) = true →
    isApex (zoneOf s loc) (l :: t) = false → nearest (isCut (zoneOf s loc)) t = some p →
    isApex (zoneOf s loc) p = true
  /-- A node with a CNAME owns exactly that record (RFC 1034 §3.6.2: no other data; one
  canonical name). Duplicated rows break this (`DnsTest.duplicate_cname`). -/
  cnameAlone : ∀ n, (rrsAt (zoneOf s loc) n).any (fun r => decide (r.rtype = RRType.CNAME)) = true →
    (rrsAt (zoneOf s loc) n).length = 1
  /-- Records are well typed: a CNAME carries a domain name (RFC 1035 §3.3.1) and an SOA its
  MINIMUM (§3.3.13). This holds for every record FBDNS's type-directed decoder produces: rows are
  unpacked with the row's TYPE in the header (`dns.UnpackRRWithHeader`, answer.go:93-94,
  344-345), and the chasing loop reads a CNAME's target as `(*dns.CNAME).Target`
  (handler.go:529). Decoding errors are outside the model. -/
  typedData : ∀ r ∈ zoneOf s loc, (r.rtype = RRType.CNAME → r.data.isTarget = true) ∧
    (r.rtype = RRType.SOA → r.data.isSoa = true)

/-- On a `getdom` line, a plain compiled row's key starts with `*` only for the root asterisk
(`DnsTest.root_asterisk`). -/
theorem compileRR_plainKey (loc : LocId) (r : RR) (h : r.owner ≠ [star]) :
    (compileRR loc true r).wild = false → (compileRR loc true r).key.head? ≠ some star := by
  unfold compileRR
  match e : r.owner with
  | [] => intro _; simp
  | [l] =>
    intro _; simp only [List.head?_cons, ne_eq, Option.some.injEq]
    intro hl; exact h (by rw [e, hl])
  | l :: m :: k =>
    by_cases hl : l = star
    · simp [hl]
    · intro _; simp [hl]

/-- Without `getdom` the row is plain, under the whole owner: a `*.` owner gives a key starting
with `*` (`DnsTest.wildcard_mx_not_synthesized`). -/
theorem compileRR_plain (loc : LocId) (r : RR) :
    compileRR loc false r = ⟨loc, r.owner, false, r.rtype, r.ttl, r.data⟩ := by
  unfold compileRR; split <;> simp_all

/-- `ZoneOk.noWildCut` holds for compiled data: no SOA or NS line runs `getdom`. -/
theorem compileRR_noWildCut (loc : LocId) (r : RR)
    (h : r.rtype = RRType.NS ∨ r.rtype = RRType.SOA) :
    (compileRR loc (getdomLine r.rtype) r).wild = false := by
  have hg : getdomLine r.rtype = false := by rcases h with h | h <;> rw [h] <;> rfl
  rw [hg, compileRR_plain]

private theorem cname_all {s : Store} {loc : LocId} (hS : ZoneOk s loc) (n : Name)
    (h : (rrsAt (zoneOf s loc) n).any (fun r => decide (r.rtype = RRType.CNAME)) = true) :
    (rrsAt (zoneOf s loc) n).all (fun r => decide (r.rtype = RRType.CNAME)) = true := by
  have hl := hS.cnameAlone n h
  match e : rrsAt (zoneOf s loc) n, hl with
  | [x], _ => rw [e] at h; simpa using h

private theorem lookupRows_eq (s : Store) (loc : LocId) (k : Name) :
    lookupRows s loc k = (view s loc).filter (fun r => decide (r.key = k)) := by
  unfold lookupRows view keyRows
  split <;> simp only [List.nil_append, List.filter_append, List.filter_filter] <;>
    congr 1 <;> try (congr 1; funext r; exact Bool.and_comm ..)

private theorem rrsAt_zoneOf (s : Store) (loc : LocId) (n : Name) :
    rrsAt (zoneOf s loc) n = ((view s loc).filter (fun r => decide (r.toRR.owner = n))).map Row.toRR := by
  simp [rrsAt, zoneOf, List.filter_map, Function.comp_def]

/-- Records of a name that does not start with `*` are its plain rows. -/
private theorem rrsAt_plain (s : Store) (loc : LocId) {n : Name} (hn : n.head? ≠ some star) :
    rrsAt (zoneOf s loc) n = ((lookupRows s loc n).filter (!·.wild)).map Row.toRR := by
  rw [rrsAt_zoneOf, lookupRows_eq, List.filter_filter]
  congr 1; apply List.filter_congr; intro r _
  cases hw : r.wild <;> simp [Row.toRR, hw]
  intro h; exact hn (by simp [← h])

/-- Records of `*.a` are the wildcard rows under key `a`. -/
private theorem rrsAt_wild {s : Store} {loc : LocId} (hS : ZoneOk s loc) (a : Name) :
    rrsAt (zoneOf s loc) (star :: a) = ((lookupRows s loc a).filter (·.wild)).map Row.toRR := by
  rw [rrsAt_zoneOf, lookupRows_eq, List.filter_filter]
  congr 1; apply List.filter_congr; intro r hr
  cases hw : r.wild <;> simp [Row.toRR, hw]
  intro h; exact hS.plainKeys r hr hw (by simp [h])

private theorem owns_eq_rrsAt (z : Zone) (n : Name) : owns z n = !(rrsAt z n).isEmpty := by
  simp only [owns, rrsAt]
  cases h : (z.filter fun r => decide (r.owner = n)).isEmpty
  · simp only [List.isEmpty_eq_false_iff_exists_mem, List.mem_filter] at h
    obtain ⟨r, hr, he⟩ := h; simp [List.any_eq_true]; exact ⟨r, hr, by simpa using he⟩
  · simp only [List.isEmpty_iff, filter_nil_iff] at h
    simp [List.any_eq_false]; intro r hr he; exact h r hr (by simp [he])

private theorem exists_of_owns {z : Zone} {n : Name} (h : owns z n = true) : «exists» z n = true := by
  simp only [owns, «exists», List.any_eq_true] at h ⊢
  obtain ⟨r, hr, he⟩ := h
  exact ⟨r, hr, by simp at he; simp [he]⟩

private theorem exists_of_owns_star {z : Zone} {n : Name} (h : owns z (star :: n) = true) :
    «exists» z n = true := by
  simp only [owns, «exists», List.any_eq_true] at h ⊢
  obtain ⟨r, hr, he⟩ := h
  exact ⟨r, hr, by simp at he; simp [he, List.suffix_cons]⟩

/-! ### `IsAuthoritative` -/

private theorem scanAuth_eq : ∀ (rows : List Row) (ns auth : Bool), scanAuth rows ns auth =
    (ns || rows.any (fun r => !r.wild && decide (r.rtype = RRType.NS)),
     auth || rows.any (fun r => !r.wild && decide (r.rtype = RRType.SOA)))
  | [], ns, auth => by simp [scanAuth]
  | r :: rs, ns, auth => by
    have ih := scanAuth_eq rs
    simp only [scanAuth, List.foldl_cons] at ih ⊢
    cases hw : r.wild <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;>
      rw [ih] <;> simp [hw, Bool.or_assoc]

/-- One iteration of the walk scans the location key and the default key. -/
private theorem authScan_eq (s : Store) (loc : LocId) (q : Name) :
    (let p := if loc ≠ zeroId then scanAuth (keyRows s loc q) false false else (false, false)
     if !p.2 || !p.1 then scanAuth (keyRows s zeroId q) p.1 p.2 else p) =
    ((lookupRows s loc q).any (fun r => !r.wild && decide (r.rtype = RRType.NS)),
     (lookupRows s loc q).any (fun r => !r.wild && decide (r.rtype = RRType.SOA))) := by
  simp only [lookupRows]
  by_cases hl : loc = zeroId
  · simp only [hl, ne_eq, not_true_eq_false, ↓reduceIte, Bool.not_false, Bool.or_self, scanAuth_eq,
      Bool.false_or, List.nil_append]
  · simp only [hl, ne_eq, not_false_eq_true, ↓reduceIte, scanAuth_eq, Bool.false_or, List.any_append]
    cases (keyRows s loc q).any (fun r => !r.wild && decide (r.rtype = RRType.NS)) <;>
      cases (keyRows s loc q).any (fun r => !r.wild && decide (r.rtype = RRType.SOA)) <;> rfl

private theorem isCut_eq {s : Store} {loc : LocId} (hS : ZoneOk s loc) (q : Name) :
    isCut (zoneOf s loc) q = (lookupRows s loc q).any (fun r => !r.wild && decide (r.rtype = RRType.NS)) := by
  rw [isCut, rrsAt_zoneOf, lookupRows_eq, List.any_map, List.any_filter, List.any_filter]
  apply any_congr'; intro r hr
  cases hw : r.wild
  · simp [Row.toRR, hw]
  · have := (hS.noWildCut r hr hw).1; simp [Row.toRR, hw, this]

private theorem isApex_eq {s : Store} {loc : LocId} (hS : ZoneOk s loc) (q : Name) :
    isApex (zoneOf s loc) q = (lookupRows s loc q).any (fun r => !r.wild && decide (r.rtype = RRType.SOA)) := by
  rw [isApex, rrsAt_zoneOf, lookupRows_eq, List.any_map, List.any_filter, List.any_filter]
  apply any_congr'; intro r hr
  cases hw : r.wild
  · simp [Row.toRR, hw]
  · have := (hS.noWildCut r hr hw).2; simp [Row.toRR, hw, this]

/-- `IsAuthoritative` finds the nearest cut; it is authoritative iff that cut is an apex. -/
theorem isAuthoritative_eq {s : Store} {loc : LocId} (hS : ZoneOk s loc) : ∀ q : Name,
    isAuthoritative s loc q = match nearest (isCut (zoneOf s loc)) q with
      | some c => (true, isApex (zoneOf s loc) c, c)
      | none => (false, false, []) := by
  intro q
  induction q with
  | nil =>
    simp only [isAuthoritative]; rw [authWalk]
    rw [authScan_eq, ← isCut_eq hS, ← isApex_eq hS]
    simp only [nearest]
    cases hc : isCut (zoneOf s loc) [] <;> simp
    cases ha : isApex (zoneOf s loc) [] <;> simp_all [hS.apexHasNs [] ]
  | cons l t ih =>
    simp only [isAuthoritative] at ih ⊢; rw [authWalk]
    rw [authScan_eq, ← isCut_eq hS, ← isApex_eq hS]
    simp only [nearest]
    cases hc : isCut (zoneOf s loc) (l :: t) <;> simp
    have ha : isApex (zoneOf s loc) (l :: t) = false := by
      cases h : isApex (zoneOf s loc) (l :: t)
      · rfl
      · simp_all [hS.apexHasNs (l :: t) h]
    rw [ha, ih]

/-! ### Zone search (RFC 1034 §4.3.2 steps 2 and 3b) -/

private theorem suffix_total {b c q : Name} (hb : b <:+ q) (hc : c <:+ q) : b <:+ c ∨ c <:+ b := by
  rcases Nat.le_total b.length c.length with h | h
  · exact Or.inl (List.suffix_of_suffix_length_le hb hc h)
  · exact Or.inr (List.suffix_of_suffix_length_le hc hb h)

private theorem highestCut_nearest {z : Zone} : ∀ {q c : Name}, nearest (isCut z) q = some c →
    highestCut z c q = none
  | [], c, h => by
    simp only [nearest] at h; split at h <;> cases h; simp [highestCut]
  | l :: t, c, h => by
    simp only [nearest] at h; split at h
    · cases h; simp [highestCut]
    · simp only [highestCut, highestCut_nearest h]; split <;> simp_all

private theorem highestCut_deleg {z : Zone} {p ct : Name} {l : Label}
    (hp : nearest (isCut z) ct = some p) : ∀ {q : Name}, nearest (isCut z) q = some (l :: ct) →
    highestCut z p q = some (l :: ct)
  | [], h => by simp only [nearest] at h; split at h <;> cases h
  | l' :: t', h => by
    have hpc := (nearest_spec hp).1
    simp only [nearest] at h; split at h
    · cases h
      simp [highestCut, highestCut_nearest hp, ne_cons_of_suffix hpc |>.symm, *]
    · have hct := (nearest_spec h).1
      have hne : l' :: t' ≠ p := (ne_cons_of_suffix
        (hpc.trans ((List.suffix_cons l ct).trans hct))).symm
      simp [highestCut, hne, highestCut_deleg hp h]

theorem lookup_of_none {s : Store} {loc : LocId} (hS : ZoneOk s loc) {q : Name}
    (hc : nearest (isCut (zoneOf s loc)) q = none) (qtype : UInt16) :
    lookup (zoneOf s loc) q qtype = .refused := by
  simp [lookup, nearest_none_mono hS.apexHasNs hc]

theorem lookup_of_apex {s : Store} {loc : LocId} (hS : ZoneOk s loc) {q c : Name}
    (hc : nearest (isCut (zoneOf s loc)) q = some c) (ha : isApex (zoneOf s loc) c = true)
    (qtype : UInt16) : nearest (isApex (zoneOf s loc)) q = some c ∧
      lookup (zoneOf s loc) q qtype = matchZone (zoneOf s loc) c q qtype := by
  obtain ⟨h1, -, h3⟩ := nearest_spec hc
  have hn : nearest (isApex (zoneOf s loc)) q = some c := nearest_eq h1 ha fun b hb hcb hne => by
    cases h : isApex (zoneOf s loc) b
    · rfl
    · have := h3 b hb hcb hne; simp_all [hS.apexHasNs b h]
  exact ⟨hn, by simp [lookup, hn, highestCut_nearest hc]⟩

theorem lookup_of_deleg {s : Store} {loc : LocId} (hS : ZoneOk s loc) {q c : Name}
    (hc : nearest (isCut (zoneOf s loc)) q = some c) (ha : isApex (zoneOf s loc) c = false)
    (qtype : UInt16) : lookup (zoneOf s loc) q qtype = .referral c := by
  obtain ⟨hcq, hcut, h3⟩ := nearest_spec hc
  obtain ⟨a, haz⟩ := Option.isSome_iff_exists.mp (hS.cutInZone c hcut)
  obtain ⟨hac, haa, -⟩ := nearest_spec haz
  cases c with
  | nil => rw [List.suffix_nil.mp hac] at haa; simp_all
  | cons l ct =>
    have hact : a <:+ ct := by
      rcases List.suffix_cons_iff.mp hac with rfl | h
      · simp_all
      · exact h
    obtain ⟨p, hp⟩ : ∃ p, nearest (isCut (zoneOf s loc)) ct = some p := by
      cases h : nearest (isCut (zoneOf s loc)) ct
      · have := nearest_none h a hact; simp_all [hS.apexHasNs a haa]
      · exact ⟨_, rfl⟩
    have hpa := hS.delegationTop l ct p hcut ha hp
    obtain ⟨hpct, -, hp3⟩ := nearest_spec hp
    have hpq : p <:+ q := hpct.trans ((List.suffix_cons l ct).trans hcq)
    have hn : nearest (isApex (zoneOf s loc)) q = some p := nearest_eq hpq hpa fun b hb hpb hne => by
      cases h : isApex (zoneOf s loc) b
      · rfl
      · rcases suffix_total hb hcq with hbc | hcb
        · by_cases e : b = l :: ct
          · subst e; simp_all
          · rcases List.suffix_cons_iff.mp hbc with e' | hbct
            · exact absurd e' e
            · have := hp3 b hbct hpb hne; simp_all [hS.apexHasNs b h]
        · by_cases e : b = l :: ct
          · subst e; simp_all
          · have := h3 b hb hcb e; simp_all [hS.apexHasNs b h]
    simp [lookup, hn, highestCut_deleg hp hc]

/-! ### `FindAnswer` (RFC 1034 §4.3.2 steps 3a and 3c) -/

/-- The query conditions under which FBDNS's matching agrees with RFC 1034 and RFC 4592. Each
field fails in a counterexample of `Examples/Divergences.lean`. -/
structure QueryOk (z : Zone) (q : Name) : Prop where
  /-- QNAME does not start with `*` (a query for the wildcard owner itself). -/
  noStar : q.head? ≠ some star
  /-- QNAME is not an empty non-terminal. -/
  notEnt : «exists» z q = true → owns z q = true
  /-- The source of synthesis is not an empty non-terminal. -/
  sourceOwns : ∀ ce, «exists» z q = false → nearest («exists» z) q = some ce →
    «exists» z (star :: ce) = true → owns z (star :: ce) = true
  /-- The labels synthesis replaces are wildsafe. -/
  wildsafeBelow : ∀ ce, «exists» z q = false → nearest («exists» z) q = some ce →
    owns z (star :: ce) = true → (q.take (q.length - ce.length)).all wildsafe = true
  /-- Without a source of synthesis, no wildcard sits between the closest encloser and the apex. -/
  noAlternate : ∀ ce Z, «exists» z q = false → nearest («exists» z) q = some ce →
    owns z (star :: ce) = false → nearest (isApex z) q = some Z →
    ∀ a, Z <:+ a → a <:+ ce → a ≠ ce → owns z (star :: a) = false

private theorem plainRows_isEmpty (s : Store) (loc : LocId) {q : Name} (hn : q.head? ≠ some star) :
    ((lookupRows s loc q).filter (·.wild == false)).isEmpty = !owns (zoneOf s loc) q := by
  rw [owns_eq_rrsAt, rrsAt_plain s loc hn]; simp

private theorem wildRows_isEmpty {s : Store} {loc : LocId} (hS : ZoneOk s loc) (b : Name) :
    ((lookupRows s loc b).filter (·.wild == true)).isEmpty = !owns (zoneOf s loc) (star :: b) := by
  rw [owns_eq_rrsAt, rrsAt_wild hS]; simp

private theorem findWalk_wild_none {s : Store} {loc : LocId} (hS : ZoneOk s loc) {Z : Name}
    (qtype : UInt16) : ∀ {a : Name}, Z <:+ a →
    (∀ b, b <:+ a → Z <:+ b → owns (zoneOf s loc) (star :: b) = false) →
    findWalk s loc Z qtype a true = none
  | [], hZ, hb => by
    have e := List.suffix_nil.mp hZ; subst e
    have hE := wildRows_isEmpty hS []
    rw [hb [] (List.suffix_refl _) (List.suffix_refl _), Bool.not_false] at hE
    rw [findWalk]; simp only [hE, Bool.not_true, Bool.false_eq_true, ite_false]; simp
  | l :: t, hZ, hb => by
    have hE := wildRows_isEmpty hS (l :: t)
    rw [hb _ (List.suffix_refl _) hZ, Bool.not_false] at hE
    rw [findWalk]; simp only [hE, Bool.not_true, Bool.false_eq_true, ite_false]
    split
    · rfl
    · rename_i hne
      have hZt : Z <:+ t := by
        rcases List.suffix_cons_iff.mp hZ with e | h
        · subst e; simp at hne
        · exact h
      split
      · exact findWalk_wild_none hS qtype hZt fun b h1 h2 => hb b (h1.trans (List.suffix_cons _ _)) h2
      · rfl

private theorem findWalk_wild_found {s : Store} {loc : LocId} (hS : ZoneOk s loc) {Z ce : Name}
    (qtype : UInt16) (hown : owns (zoneOf s loc) (star :: ce) = true) : ∀ {a : Name}, ce <:+ a →
    (∀ b, b <:+ a → ce <:+ b → b ≠ ce → owns (zoneOf s loc) (star :: b) = false ∧ b ≠ Z) →
    (a.take (a.length - ce.length)).all wildsafe = true →
    findWalk s loc Z qtype a true =
      some (((lookupRows s loc ce).filter (·.wild == true)).filter (selects qtype ·.rtype))
  | [], hce, _, _ => by
    have e := List.suffix_nil.mp hce; subst e
    have hE := wildRows_isEmpty hS []; rw [hown, Bool.not_true] at hE
    rw [findWalk]; simp only [hE, Bool.not_false, ite_true]
  | l :: t, hce, hb, hw => by
    rcases List.suffix_cons_iff.mp hce with e | hct
    · subst e
      have hE := wildRows_isEmpty hS (l :: t); rw [hown, Bool.not_true] at hE
      rw [findWalk]; simp only [hE, Bool.not_false, ite_true]
    · have hne := ne_cons_of_suffix (l := l) hct
      obtain ⟨ho, hZ⟩ := hb _ (List.suffix_refl _) hce (Ne.symm hne)
      have hE := wildRows_isEmpty hS (l :: t); rw [ho, Bool.not_false] at hE
      have hlen := hct.length_le
      have htake : (l :: t).take ((l :: t).length - ce.length) =
          l :: t.take (t.length - ce.length) := by
        simp only [List.length_cons]; rw [show t.length + 1 - ce.length = t.length - ce.length + 1 by omega]
        rfl
      rw [htake, List.all_cons, Bool.and_eq_true] at hw
      rw [findWalk]
      simp only [hE, Bool.not_true, Bool.false_eq_true, ite_false, hZ, hw.1, ite_true]
      exact findWalk_wild_found hS qtype hown hct
        (fun b h1 h2 h3 => hb b (h1.trans (List.suffix_cons _ _)) h2 h3) hw.2

/-- `parseResult`'s type filter equals step 3a's selection on a node without mixed CNAME data. -/
theorem select_rows {z : Zone} {n q : Name} {rs : List Row} (hrs : rrsAt z n = rs.map Row.toRR)
    (hX : (rrsAt z n).any (fun r => decide (r.rtype = RRType.CNAME)) = true →
      (rrsAt z n).all (fun r => decide (r.rtype = RRType.CNAME)) = true) (qtype : UInt16) :
    (rs.filter (selects qtype ·.rtype)).map (Row.answerAs q) =
      (selectAt z n qtype).map (fun r => { r with owner := q }) := by
  have hmap : ∀ P : RR → Bool, ((rrsAt z n).filter P).map (fun r => { r with owner := q }) =
      (rs.filter (fun r => P r.toRR)).map (Row.answerAs q) := by
    intro P; rw [hrs, List.filter_map, List.map_map]; rfl
  simp only [selectAt]
  split
  · rename_i hc
    rw [hmap]; congr 1; apply List.filter_congr; intro r hr
    have hall := hX (by simp only [Bool.and_eq_true] at hc; exact hc.2)
    rw [List.all_eq_true] at hall
    have := hall r.toRR (by rw [hrs]; exact List.mem_map_of_mem hr)
    simp_all [selects, Row.toRR]
  · rename_i hc
    rw [hmap]; congr 1; apply List.filter_congr; intro r hr
    simp only [selects, Row.toRR]
    by_cases hcn : r.rtype = RRType.CNAME
    · have hany : (rrsAt z n).any (fun r => decide (r.rtype = RRType.CNAME)) = true := by
        rw [List.any_eq_true]; exact ⟨r.toRR, by rw [hrs]; exact List.mem_map_of_mem hr, by simp [Row.toRR, hcn]⟩
      simp only [hany, Bool.and_true, Bool.and_eq_true, not_and] at hc
      by_cases hq : qtype = RRType.CNAME <;> simp_all
    · have h' : decide (r.rtype = RRType.CNAME) = false := by simpa using hcn
      rw [h', Bool.false_or, Bool.or_comm]
      rfl

/-- `matchZone` over the pooled records: what FBDNS's label walk computes. It equals `matchZone`
on every query in a zone of well-formed data (`matchZone_eq_pooled`). -/
def matchPooled (z : Zone) (apex q : Name) (qtype : UInt16) : Lookup :=
  if «exists» z q then .found apex (selectAt z q qtype)
  else match nearest («exists» z) q with
    | some ce =>
      if «exists» z (star :: ce) then .found apex (selectAt z (star :: ce) qtype)
      else .nxdomain apex
    | none => .nxdomain apex

/-- `FindAnswer` at the apex agrees with step 3 over the pooled records, under the query
conditions. -/
theorem findAnswer_eq {s : Store} {loc : LocId} (hS : ZoneOk s loc) {q Z : Name}
    (hq : QueryOk (zoneOf s loc) q) (hZ : nearest (isApex (zoneOf s loc)) q = some Z)
    (sample : Sampler) (maxAns : Nat) (qtype : UInt16) :
    findAnswer sample maxAns s loc Z q qtype =
      match matchPooled (zoneOf s loc) Z q qtype with
      | .found _ rrs => (arrange sample maxAns (rrs.map fun r => { r with owner := q }), RCode.noError)
      | _ => ([], RCode.nxDomain) := by
  obtain ⟨hZq, hZa, -⟩ := nearest_spec hZ
  have hZo : owns (zoneOf s loc) Z = true := by
    rw [owns_eq_rrsAt]; simp only [isApex, List.any_eq_true] at hZa
    obtain ⟨r, hr, -⟩ := hZa; cases h : rrsAt (zoneOf s loc) Z <;> simp_all
  have hZe := exists_of_owns hZo
  have hP := plainRows_isEmpty s loc hq.noStar (q := q)
  unfold findAnswer matchPooled
  rw [findWalk.eq_def]
  cases he : «exists» (zoneOf s loc) q
  · -- step 3c
    have hno : owns (zoneOf s loc) q = false := by
      cases h : owns (zoneOf s loc) q
      · rfl
      · rw [exists_of_owns h] at he; cases he
    rw [hno, Bool.not_false] at hP
    have hqZ : ¬q = Z := by intro h; subst h; rw [hZe] at he; cases he
    simp only [hP, Bool.not_true, Bool.false_eq_true, hqZ, ↓reduceIte]
    obtain ⟨ce, hce⟩ : ∃ ce, nearest («exists» (zoneOf s loc)) q = some ce := by
      cases h : nearest («exists» (zoneOf s loc)) q
      · have := nearest_none h Z hZq; rw [hZe] at this; cases this
      · exact ⟨_, rfl⟩
    obtain ⟨hceq, hcee, hce3⟩ := nearest_spec hce
    have hZce : Z <:+ ce := by
      rcases suffix_total hZq hceq with h | h
      · exact h
      · by_cases e : Z = ce
        · rw [e]; exact List.suffix_refl _
        · have := hce3 Z hZq h e; rw [hZe] at this; cases this
    -- names strictly between QNAME and the closest encloser own no wildcard
    have hbetween : ∀ b, b <:+ q → ce <:+ b → b ≠ ce → owns (zoneOf s loc) (star :: b) = false := by
      intro b h1 h2 h3
      cases h : owns (zoneOf s loc) (star :: b)
      · rfl
      · have := hce3 b h1 h2 h3; rw [exists_of_owns_star h] at this; cases this
    cases q with
    | nil => rw [List.suffix_nil.mp hceq] at hcee; rw [hcee] at he; cases he
    | cons l t =>
      simp only [hce]
      have hcet : ce <:+ t := by
        rcases List.suffix_cons_iff.mp hceq with e | h
        · rw [e] at hcee; rw [hcee] at he; cases he
        · exact h
      cases hse : «exists» (zoneOf s loc) (star :: ce)
      · have hso : owns (zoneOf s loc) (star :: ce) = false := by
          cases h : owns (zoneOf s loc) (star :: ce)
          · rfl
          · rw [exists_of_owns h] at hse; cases hse
        simp only [Bool.false_eq_true, ite_false]
        have hw : (if wildsafe l = true then findWalk s loc Z qtype t true else none) = none := by
          split
          · have hZt : Z <:+ t := hZce.trans hcet
            refine findWalk_wild_none hS qtype hZt fun b h1 h2 => ?_
            rcases suffix_total (h1.trans (List.suffix_cons l t)) hceq with hbc | hcb
            · by_cases e : b = ce
              · rw [e]; exact hso
              · exact hq.noAlternate ce Z he hce hso hZ b h2 hbc e
            · by_cases e : b = ce
              · rw [e]; exact hso
              · exact hbetween b (h1.trans (List.suffix_cons l t)) hcb e
          · rfl
        rw [hw]
      · have hso := hq.sourceOwns ce he hce hse
        have hw := hq.wildsafeBelow ce he hce hso
        have hlen := hcet.length_le
        have htake : (l :: t).take ((l :: t).length - ce.length) =
            l :: t.take (t.length - ce.length) := by
          simp only [List.length_cons]
          rw [show t.length + 1 - ce.length = t.length - ce.length + 1 by omega]; rfl
        rw [htake, List.all_cons, Bool.and_eq_true] at hw
        simp only [hw.1, ite_true]
        rw [findWalk_wild_found hS qtype hso hcet (fun b h1 h2 h3 => ⟨hbetween b
          (h1.trans (List.suffix_cons l t)) h2 h3, fun e => by
            subst e
            exact h3 (List.IsSuffix.eq_of_length h2 (Nat.le_antisymm h2.length_le hZce.length_le)).symm⟩)
          hw.2]
        simp only
        congr 2
        have hrs := rrsAt_wild hS ce (loc := loc)
        rw [← select_rows hrs (cname_all hS _) qtype]; simp
  · -- step 3a
    rw [hq.notEnt he, Bool.not_true] at hP
    simp only [hP, Bool.not_false, ite_true]
    congr 2
    rw [← select_rows (rrsAt_plain s loc hq.noStar) (cname_all hS _) qtype]; simp

/-! ### Zone scoping (RFC 4592 §3.1) -/

/-- Under `ZoneOk`, a name starting with `*` is neither a cut nor an apex: wildcard rows are
never SOA or NS, and no plain key starts with `*`. -/
private theorem star_not_cut {s : Store} {loc : LocId} (hS : ZoneOk s loc) (ce : Name) :
    isCut (zoneOf s loc) (star :: ce) = false ∧ isApex (zoneOf s loc) (star :: ce) = false := by
  have h : ∀ P : Row → Bool, (lookupRows s loc (star :: ce)).any (fun r => !r.wild && P r) = false := by
    intro P
    cases e : (lookupRows s loc (star :: ce)).any (fun r => !r.wild && P r)
    · rfl
    · obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp e
      rw [lookupRows_eq, List.mem_filter] at hr
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      have hk : r.key = star :: ce := of_decide_eq_true hr.2
      exact absurd (by rw [hk]; rfl) (hS.plainKeys r hr.1 hp.1)
  exact ⟨by rw [isCut_eq hS]; exact h _, by rw [isApex_eq hS]; exact h _⟩

private theorem nearest_mid {p : Name → Bool} {q Z n : Name} (h : nearest p q = some Z)
    (hZn : Z <:+ n) (hnq : n <:+ q) : nearest p n = some Z := by
  obtain ⟨-, hp, h3⟩ := nearest_spec h
  exact nearest_eq hZn hp fun b hb hZb hne => h3 b (hb.trans hnq) hZb hne

private theorem nearest_congr {p p' : Name → Bool} {b : Name} (hb : p b = true) :
    ∀ {q : Name}, b <:+ q → (∀ c, b <:+ c → c <:+ q → p c = p' c) → nearest p q = nearest p' q
  | [], hbq, hag => by
    have e := List.suffix_nil.mp hbq; subst e
    have h0 := hag [] (List.suffix_refl _) (List.suffix_refl _)
    simp only [nearest, h0]
  | l :: t, hbq, hag => by
    have hag0 := hag (l :: t) hbq (List.suffix_refl _)
    by_cases e : b = l :: t
    · subst e
      have hb' : p' (l :: t) = true := hag0 ▸ hb
      simp only [nearest, hb, hb', ite_true]
    · have hbt : b <:+ t := by
        rcases List.suffix_cons_iff.mp hbq with e' | h
        · exact absurd e' e
        · exact h
      by_cases hc : p (l :: t) = true
      · have hc' : p' (l :: t) = true := hag0 ▸ hc
        simp only [nearest, hc, hc', ite_true]
      · have hc' : ¬p' (l :: t) = true := hag0 ▸ hc
        simp only [nearest, hc, hc']
        exact nearest_congr hb hbt fun c h1 h2 => hag c h1 (h2.trans (List.suffix_cons _ _))

/-- The nearest apex of a name below `n`'s zone `Z` but not in `Z` lies strictly below `n`. -/
private theorem apex_below {z : Zone} {n Z A m : Name} (hn : nearest (isApex z) n = some Z)
    (hnm : n <:+ m) (hA : nearest (isApex z) m = some A) (hAZ : A ≠ Z) : n <:+ A ∧ A ≠ n := by
  obtain ⟨hZn, hZa, hZ3⟩ := nearest_spec hn
  obtain ⟨hAm, hAa, hA3⟩ := nearest_spec hA
  have hZA : Z <:+ A := by
    rcases suffix_total (hZn.trans hnm) hAm with h | h
    · exact h
    · by_cases e : Z = A
      · rw [e]; exact List.suffix_refl _
      · have := hA3 Z (hZn.trans hnm) h e; rw [hZa] at this; cases this
  rcases suffix_total hnm hAm with h | h
  · refine ⟨h, fun e => ?_⟩
    have := hZ3 n (List.suffix_refl n) hZn (e ▸ hAZ)
    rw [← e, hAa] at this; cases this
  · have := hZ3 A h hZA hAZ; rw [hAa] at this; cases this

private theorem owns_of_apex {z : Zone} {n : Name} (h : isApex z n = true) : ∃ r ∈ z, r.owner = n := by
  obtain ⟨r, hr, -⟩ := List.any_eq_true.mp h
  obtain ⟨hz, he⟩ := List.mem_filter.mp hr
  exact ⟨r, hz, of_decide_eq_true he⟩

/-- One step up from a record of another zone: either its zone's delegation NS is in `Z`, or a
higher apex below `n` owns a record. -/
private theorem exists_zoneData_step {z : Zone} (hns : ∀ n, isApex z n = true → isCut z n = true)
    {n Z : Name} (hn : nearest (isApex z) n = some Z) {r : RR} (hr : r ∈ z) (hnr : n <:+ r.owner) :
    «exists» (zoneData z Z) n = true ∨ ∃ r2 ∈ z, n <:+ r2.owner ∧ r2.owner.length < r.owner.length := by
  obtain ⟨hZn, hZa, -⟩ := nearest_spec hn
  have hin : ∀ r1 ∈ z, inZone z Z r1 = true → n <:+ r1.owner → «exists» (zoneData z Z) n = true :=
    fun r1 h1 h2 h3 => List.any_eq_true.mpr ⟨r1, List.mem_filter.mpr ⟨h1, h2⟩, decide_eq_true h3⟩
  cases hA : nearest (isApex z) r.owner with
  | none => have := nearest_none hA Z (hZn.trans hnr); rw [hZa] at this; cases this
  | some A =>
    by_cases hAZ : A = Z
    · left; exact hin r hr (by simp [inZone, hA, hAZ]) hnr
    obtain ⟨hnA, hAn⟩ := apex_below hn hnr hA hAZ
    obtain ⟨hAr, hAa, -⟩ := nearest_spec hA
    match A, hnA, hAn, hAr, hAa with
    | [], hnA, hAn, _, _ => exact absurd (List.suffix_nil.mp hnA).symm hAn
    | l :: p, hnA, hAn, hAr, hAa =>
      have hnp : n <:+ p := by
        rcases List.suffix_cons_iff.mp hnA with e | h
        · exact absurd e.symm hAn
        · exact h
      obtain ⟨r1, hr1, hr1o⟩ : ∃ r1 ∈ z, r1.owner = l :: p ∧ r1.rtype = RRType.NS := by
        obtain ⟨r1, hm, hns1⟩ := List.any_eq_true.mp (hns _ hAa)
        obtain ⟨hz, he⟩ := List.mem_filter.mp hm
        exact ⟨r1, hz, of_decide_eq_true he, of_decide_eq_true hns1⟩
      cases hB : nearest (isApex z) p with
      | none => have := nearest_none hB Z (hZn.trans hnp); rw [hZa] at this; cases this
      | some B =>
        by_cases hBZ : B = Z
        · left
          refine hin r1 hr1 ?_ (hr1o.1 ▸ hnA)
          simp [inZone, hr1o.1, hr1o.2, hAa, hB, hBZ]
        · right
          obtain ⟨hnB, -⟩ := apex_below hn hnp hB hBZ
          obtain ⟨hBp, hBa, -⟩ := nearest_spec hB
          obtain ⟨r2, hr2, hr2o⟩ := owns_of_apex hBa
          refine ⟨r2, hr2, hr2o ▸ hnB, ?_⟩
          have h1 := hBp.length_le
          have h2 := hAr.length_le
          simp only [List.length_cons] at h2
          rw [hr2o]; omega

/-- Under `ZoneOk.apexHasNs`, a name of zone `Z` that exists among the pooled records exists in
the zone. -/
private theorem exists_zoneData {z : Zone} (hns : ∀ n, isApex z n = true → isCut z n = true)
    {n Z : Name} (hn : nearest (isApex z) n = some Z) :
    ∀ (k : Nat) (r : RR), r ∈ z → r.owner.length ≤ k → n <:+ r.owner →
      «exists» (zoneData z Z) n = true
  | 0, r, hr, hk, hnr => by
    rcases exists_zoneData_step hns hn hr hnr with h | ⟨r2, -, -, hlt⟩
    · exact h
    · omega
  | k + 1, r, hr, hk, hnr => by
    rcases exists_zoneData_step hns hn hr hnr with h | ⟨r2, hr2, hn2, hlt⟩
    · exact h
    · exact exists_zoneData hns hn k r2 hr2 (by omega) hn2

private theorem exists_zone_eq {s : Store} {loc : LocId} (hS : ZoneOk s loc) {n Z : Name}
    (hn : nearest (isApex (zoneOf s loc)) n = some Z) :
    «exists» (zoneData (zoneOf s loc) Z) n = «exists» (zoneOf s loc) n := by
  cases h : «exists» (zoneOf s loc) n
  · cases h' : «exists» (zoneData (zoneOf s loc) Z) n
    · rfl
    · obtain ⟨r, hr, hnr⟩ := List.any_eq_true.mp h'
      have : «exists» (zoneOf s loc) n = true :=
        List.any_eq_true.mpr ⟨r, (List.mem_filter.mp hr).1, hnr⟩
      rw [h] at this; cases this
  · obtain ⟨r, hr, hnr⟩ := List.any_eq_true.mp h
    exact exists_zoneData hS.apexHasNs hn _ r hr (Nat.le_refl _) (of_decide_eq_true hnr)

private theorem rrsAt_zone {z : Zone} {n Z : Name} (hn : nearest (isApex z) n = some Z) :
    rrsAt (zoneData z Z) n = rrsAt z n := by
  unfold rrsAt zoneData
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases ho : r.owner = n
  · simp [ho, inZone, hn]
  · simp [ho]

private theorem rrsAt_zoneData (z : Zone) (Z n : Name) :
    rrsAt (zoneData z Z) n = (rrsAt z n).filter (inZone z Z) := by
  unfold rrsAt zoneData
  rw [List.filter_filter, List.filter_filter]
  apply List.filter_congr
  intro r _
  exact Bool.and_comm _ _

/-- On a query in a zone of well-formed data, matching within the zone and over the pooled records
agree: every name the match touches belongs to the zone. -/
private theorem matchZone_eq_pooled {s : Store} {loc : LocId} (hS : ZoneOk s loc) {q Z : Name}
    (hZ : nearest (isApex (zoneOf s loc)) q = some Z) (qtype : UInt16) :
    matchZone (zoneOf s loc) Z q qtype = matchPooled (zoneOf s loc) Z q qtype := by
  obtain ⟨hZq, hZa, -⟩ := nearest_spec hZ
  have hzone : ∀ n, Z <:+ n → n <:+ q → nearest (isApex (zoneOf s loc)) n = some Z :=
    fun n h1 h2 => nearest_mid hZ h1 h2
  have hsel : ∀ n, nearest (isApex (zoneOf s loc)) n = some Z →
      selectAt (zoneData (zoneOf s loc) Z) n qtype = selectAt (zoneOf s loc) n qtype := by
    intro n hn; simp only [selectAt, rrsAt_zone hn]
  have hZe : «exists» (zoneOf s loc) Z = true := by
    obtain ⟨r, hr, hro⟩ := owns_of_apex hZa
    exact List.any_eq_true.mpr ⟨r, hr, decide_eq_true (hro ▸ List.suffix_refl _)⟩
  have hqz := hzone q hZq (List.suffix_refl _)
  have hnear : nearest («exists» (zoneData (zoneOf s loc) Z)) q =
      nearest («exists» (zoneOf s loc)) q := by
    refine nearest_congr (b := Z) ?_ hZq fun c h1 h2 => exists_zone_eq hS (hzone c h1 h2)
    rw [exists_zone_eq hS (hzone Z (List.suffix_refl _) hZq)]; exact hZe
  unfold matchZone matchPooled
  rw [exists_zone_eq hS hqz, hnear, hsel q hqz]
  by_cases hq : «exists» (zoneOf s loc) q = true
  · simp only [hq, ite_true]
  · simp only [hq, Bool.false_eq_true, ite_false]
    cases hce : nearest («exists» (zoneOf s loc)) q with
    | none => rfl
    | some ce =>
      obtain ⟨hceq, -, hce3⟩ := nearest_spec hce
      have hZce : Z <:+ ce := by
        rcases suffix_total hZq hceq with h | h
        · exact h
        · by_cases e : Z = ce
          · rw [e]; exact List.suffix_refl _
          · have := hce3 Z hZq h e; rw [hZe] at this; cases this
      have hsz : nearest (isApex (zoneOf s loc)) (star :: ce) = some Z := by
        rw [nearest, (star_not_cut hS ce).2]
        exact hzone ce hZce hceq
      have hcut : isCut (zoneData (zoneOf s loc) Z) (star :: ce) = false := by
        unfold isCut; rw [rrsAt_zone hsz]; exact (star_not_cut hS ce).1
      simp only [exists_zone_eq hS hsz, hcut, hsel _ hsz, Bool.false_eq_true, ite_false]

private theorem matchZone_ne_refused (z : Zone) (apex q : Name) (qtype : UInt16) :
    matchZone z apex q qtype ≠ .refused := by
  unfold matchZone; split <;> (try split) <;> (try split) <;> (try split) <;> simp

private theorem matchZone_ne_referral (z : Zone) (apex q : Name) (qtype : UInt16) (c : Name) :
    matchZone z apex q qtype ≠ .referral c := by
  unfold matchZone; split <;> (try split) <;> (try split) <;> (try split) <;> simp

private theorem matchZone_found_apex {z : Zone} {apex q a : Name} {qtype : UInt16} {rrs : List RR}
    (h : matchZone z apex q qtype = .found a rrs) : a = apex := by
  unfold matchZone at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all

private theorem matchZone_nxdomain_apex {z : Zone} {apex q a : Name} {qtype : UInt16}
    (h : matchZone z apex q qtype = .nxdomain a) : a = apex := by
  unfold matchZone at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;> simp_all

/-- The model's first-step decision for each RFC outcome. -/
def Lookup.toStep (sample : Sampler) (maxAns : Nat) (q : Name) : Lookup → Step
  | .refused => .refused
  | .referral c => .referral c
  | .found apex rrs =>
    .answer apex (arrange sample maxAns (rrs.map fun r => { r with owner := q })) RCode.noError
  | .nxdomain apex => .answer apex [] RCode.nxDomain

/-- **Conformance of one lookup.** On well-formed data and a query meeting `QueryOk`, FBDNS's
decision before CNAME chasing is RFC 1034 §4.3.2 steps 2-3 (with RFC 4592 §3.3.1): REFUSED
outside the held zones, a referral at the delegation, or the selected records (address
records sampled by `arrange`) with NOERROR, or NXDOMAIN, at the right zone. -/
theorem step_conforms {s : Store} {loc : LocId} (hS : ZoneOk s loc) {q : Name}
    (hq : QueryOk (zoneOf s loc) q) {qtype : UInt16} (hds : qtype ≠ RRType.DS)
    (sample : Sampler) (maxAns : Nat) :
    step sample maxAns s loc q qtype = (lookup (zoneOf s loc) q qtype).toStep sample maxAns q := by
  have hds' : decide (qtype = RRType.DS) = false := by simpa using hds
  unfold step
  rw [isAuthoritative_eq hS]
  cases hc : nearest (isCut (zoneOf s loc)) q with
  | none => simp [lookup_of_none hS hc, Lookup.toStep]
  | some c =>
    cases ha : isApex (zoneOf s loc) c
    · simp [lookup_of_deleg hS hc ha, Lookup.toStep, hds', ha]
    · obtain ⟨hn, hl⟩ := lookup_of_apex hS hc ha qtype
      simp only [hl, ha, hds', Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ite_false]
      rw [findAnswer_eq hS hq hn, ← matchZone_eq_pooled hS hn qtype]
      cases hm : matchZone (zoneOf s loc) c q qtype with
      | refused => exact absurd hm (matchZone_ne_refused _ _ _ _)
      | referral c' => exact absurd hm (matchZone_ne_referral _ _ _ _ c')
      | found a rrs => rw [matchZone_found_apex hm]; rfl
      | nxdomain a => rw [matchZone_nxdomain_apex hm]; rfl

/-! ### Responses (RFC 2308 §2.1-§3, RFC 1035 §4.1.1) -/

/-- WRS keeps `min maxAns n` of the `n` candidates, as a reordering of a sublist
(wrs.go:53-131). -/
def ValidSampler (sample : Sampler) : Prop :=
  ∀ (k : Nat) (l : List RR), (sample k l).length = min k l.length ∧
    ∃ t : List RR, List.Sublist t l ∧ List.Perm t (sample k l)

private theorem sample_mem {sample : Sampler} (hV : ValidSampler sample) {k : Nat} {l : List RR} {x : RR}
    (h : x ∈ sample k l) : x ∈ l := by
  obtain ⟨-, t, ht, hp⟩ := hV k l; exact ht.subset (hp.mem_iff.mpr h)

private theorem sample_nil {sample : Sampler} (hV : ValidSampler sample) (k : Nat) : sample k [] = [] :=
  List.eq_nil_of_length_eq_zero (by simp [(hV k []).1])

private theorem arrange_nil {sample : Sampler} (hV : ValidSampler sample) (k : Nat) :
    arrange sample k [] = [] := by simp [arrange, sample_nil hV]

/-- With at least one answer allowed, sampling never empties a non-empty answer. -/
theorem arrange_eq_nil {sample : Sampler} (hV : ValidSampler sample) {k : Nat} (hk : 1 ≤ k)
    (rrs : List RR) : arrange sample k rrs = [] ↔ rrs = [] := by
  constructor
  · intro h
    simp only [arrange, List.append_eq_nil_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have e2 := (hV k (rrs.filter (fun r => decide (r.rtype = RRType.A)))).1
    have e3 := (hV k (rrs.filter (fun r => decide (r.rtype = RRType.AAAA)))).1
    rw [h2, List.length_nil] at e2; rw [h3, List.length_nil] at e3
    have hA := List.eq_nil_of_length_eq_zero
      (show (rrs.filter (fun r => decide (r.rtype = RRType.A))).length = 0 by omega)
    have hB := List.eq_nil_of_length_eq_zero
      (show (rrs.filter (fun r => decide (r.rtype = RRType.AAAA))).length = 0 by omega)
    rw [filter_nil_iff] at h1 hA hB
    apply eq_nil_of_forall
    intro r hr
    have := h1 r hr; have := hA r hr; have := hB r hr; simp_all
  · intro h; subst h; exact arrange_nil hV k

/-- Cuts (hence apexes) never start with `*`. -/
theorem cut_head {s : Store} {loc : LocId} (hS : ZoneOk s loc) {n : Name}
    (h : isCut (zoneOf s loc) n = true) : n.head? ≠ some star := by
  intro e
  rw [isCut_eq hS, lookupRows_eq, List.any_filter, List.any_eq_true] at h
  obtain ⟨r, hr, hk⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hk
  exact hS.plainKeys r hr hk.2.1 (by rw [hk.1]; exact e)

/-- `FindSOA` returns the RFC 2308 §3 SOA when the SOA TTL does not exceed MINIMUM. -/
theorem findSoa_eq {s : Store} {loc : LocId} {Z : Name}
    (hZ : Z.head? ≠ some star)
    (hsoa : ∀ r ∈ zoneOf s loc, r.rtype = RRType.SOA → ∃ m, r.data = .soa m ∧ r.ttl ≤ m) :
    findSoa s loc Z = negativeSoa (zoneOf s loc) Z := by
  unfold findSoa negativeSoa
  rw [rrsAt_plain s loc hZ, List.filter_map, List.filter_filter, ← List.map_take, List.map_map]
  rw [show (fun a => ((fun x => decide (x.rtype = RRType.SOA)) ∘ Row.toRR) a && !a.wild) =
      (fun r => !r.wild && decide (r.rtype = RRType.SOA)) by funext r; exact Bool.and_comm _ _]
  apply List.map_congr_left
  intro r hr
  have hr' := List.mem_of_mem_take hr
  rw [List.mem_filter] at hr'
  obtain ⟨hrl, hrw⟩ := hr'
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hrw
  have hmem : r.toRR ∈ zoneOf s loc := by
    rw [lookupRows_eq, List.mem_filter] at hrl
    exact List.mem_map_of_mem hrl.1
  obtain ⟨m, hm, hle⟩ := hsoa _ hmem (by simp [Row.toRR, hrw.2])
  rw [lookupRows_eq, List.mem_filter, decide_eq_true_eq] at hrl
  simp only [Row.toRR] at hm hle
  simp [Function.comp, Row.toRR, Row.answerAs, hrw.1, hrl.2, hm, Nat.min_eq_left hle]

/-- `GetNs` returns the step 3b NS records of the cut. -/
theorem getNs_eq (s : Store) (loc : LocId) {c : Name} (hc : c.head? ≠ some star) :
    getNs s loc c = referralNs (zoneOf s loc) c := by
  unfold getNs referralNs
  rw [rrsAt_plain s loc hc, List.filter_map, List.filter_filter]
  rw [show (fun a => ((fun x => decide (x.rtype = RRType.NS)) ∘ Row.toRR) a && !a.wild) =
      (fun r => !r.wild && decide (r.rtype = RRType.NS)) by funext r; exact Bool.and_comm _ _]
  apply List.map_congr_left
  intro r hr
  rw [List.mem_filter, lookupRows_eq, List.mem_filter, decide_eq_true_eq] at hr
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hr
  simp [Row.toRR, Row.answerAs, hr.1.2, hr.2.1]

private theorem matchZone_found_select {z : Zone} {apex q a : Name} {qtype : UInt16} {rrs : List RR}
    (h : matchZone z apex q qtype = .found a rrs) :
    rrs = [] ∨ ∃ node, rrs = selectAt (zoneData z apex) node qtype := by
  unfold matchZone at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try split at h) <;>
    first | (cases h; exact Or.inr ⟨_, rfl⟩) | (cases h; exact Or.inl rfl) | cases h

/-- The chasing loop does nothing unless the answer is exactly one CNAME. -/
theorem chaseLoop_idle {cfg : Config} {sample : Sampler} {s : Store} {sel : Selector} {q : Query}
    {scope0 fuel : Nat} {answer ans : List RR}
    (h : ∀ r t, ans = [r] → r.rtype = RRType.CNAME → r.data = .target t → False) :
    chaseLoop cfg sample s sel q scope0 fuel answer ans = some answer := by
  match ans, fuel with
  | [], _ => simp [chaseLoop]
  | _ :: _ :: _, _ => simp [chaseLoop]
  | [r], 0 => unfold chaseLoop; split <;> rfl
  | [r], f + 1 =>
    by_cases hc : r.rtype = RRType.CNAME
    · cases hd : r.data with
      | target t => exact absurd (h r t rfl hc hd) id
      | soa m => simp [chaseLoop, hc, hd]
      | other b => simp [chaseLoop, hc, hd]
    · have hc' : (!decide (r.rtype = RRType.CNAME)) = true := by simpa using hc
      unfold chaseLoop; simp only [hc', ite_true]

/-- An arranged answer is one CNAME only when the records are that one CNAME. -/
private theorem arrange_single_cname {sample : Sampler} (hV : ValidSampler sample) {k : Nat}
    {rrs : List RR} {q : Name} {r : RR} (hsingle : ∀ x ∈ rrs, x.rtype = RRType.CNAME → rrs = [x])
    (h : arrange sample k (rrs.map fun x => { x with owner := q }) = [r])
    (hc : r.rtype = RRType.CNAME) :
    ∃ r0, rrs = [r0] ∧ r0.rtype = RRType.CNAME ∧ r0.data = r.data := by
  have hmem : r ∈ arrange sample k (rrs.map fun x => { x with owner := q }) := by rw [h]; simp
  simp only [arrange, List.mem_append] at hmem
  have hr : r ∈ rrs.map fun x => { x with owner := q } := by
    rcases hmem with (h1 | h2) | h3
    · exact (List.mem_filter.mp h1).1
    · have := (List.mem_filter.mp (sample_mem hV h2)).2; simp [hc] at this; contradiction
    · have := (List.mem_filter.mp (sample_mem hV h3)).2; simp [hc] at this; contradiction
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
  have hc0 : r0.rtype = RRType.CNAME := by simpa using hc
  exact ⟨r0, hsingle r0 hr0 hc0, hc0, rfl⟩

private theorem highestCut_cut {z : Zone} {apex : Name} : ∀ {q c : Name}, highestCut z apex q = some c →
    isCut z c = true
  | [], c, h => by simp only [highestCut] at h; split at h <;> (try split at h) <;> simp_all
  | l :: t, c, h => by
    simp only [highestCut] at h
    split at h
    · cases h
    · split at h
      · rename_i c' heq; cases h; exact highestCut_cut heq
      · split at h <;> simp_all

private theorem lookup_found {z : Zone} {q apex : Name} {qtype : UInt16} {rrs : List RR}
    (h : lookup z q qtype = .found apex rrs) :
    isApex z apex = true ∧ (rrs = [] ∨ ∃ node, rrs = selectAt (zoneData z apex) node qtype) := by
  unfold lookup at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · rw [matchZone_found_apex h]; exact ⟨(nearest_spec ha).2.1, matchZone_found_select h⟩

/-- A selection in a zone that contains a CNAME is that one record. -/
private theorem select_zone_single {s : Store} {loc : LocId} (hS : ZoneOk s loc) {Z node : Name}
    {qtype : UInt16} {x : RR} (hx : x ∈ selectAt (zoneData (zoneOf s loc) Z) node qtype)
    (hc : x.rtype = RRType.CNAME) : selectAt (zoneData (zoneOf s loc) Z) node qtype = [x] := by
  obtain ⟨P, hP⟩ : ∃ P, selectAt (zoneData (zoneOf s loc) Z) node qtype =
      ((rrsAt (zoneOf s loc) node).filter (inZone (zoneOf s loc) Z)).filter P := by
    simp only [selectAt, rrsAt_zoneData]; split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  rw [hP] at hx ⊢
  have hx1 := List.mem_filter.mp hx
  have hx2 := List.mem_filter.mp hx1.1
  have hl := hS.cnameAlone node (List.any_eq_true.mpr ⟨x, hx2.1, by simp [hc]⟩)
  match e : rrsAt (zoneOf s loc) node, hl with
  | [y], _ =>
    have hxy : x = y := by rw [e] at hx2; simpa using hx2.1
    subst hxy
    simp [hx2.2, hx1.2]

/-- Found records containing a CNAME are that one record. -/
private theorem lookup_single {s : Store} {loc : LocId} (hS : ZoneOk s loc) {q apex : Name}
    {qtype : UInt16} {rrs : List RR} (hl : lookup (zoneOf s loc) q qtype = .found apex rrs) :
    ∀ x ∈ rrs, x.rtype = RRType.CNAME → rrs = [x] := by
  intro x hx hc
  rcases (lookup_found hl).2 with hnil | ⟨node, hnode⟩
  · rw [hnil] at hx; cases hx
  · rw [hnode] at hx ⊢; exact select_zone_single hS hx hc

private theorem lookup_nxdomain {z : Zone} {q apex : Name} {qtype : UInt16}
    (h : lookup z q qtype = .nxdomain apex) : isApex z apex = true := by
  unfold lookup at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · rw [matchZone_nxdomain_apex h]; exact (nearest_spec ha).2.1

private theorem lookup_referral {z : Zone} {q c : Name} {qtype : UInt16}
    (h : lookup z q qtype = .referral c) : isCut z c = true := by
  unfold lookup at h
  split at h
  · cases h
  · split at h
    · cases h; exact highestCut_cut ‹_›
    · exact absurd h (matchZone_ne_referral _ _ _ _ c)

/-- **Conformance of a response.** When the RFC answer involves no CNAME restart, FBDNS sends
exactly the RFC 1034/2308 response: the same RCODE, AA bit and authority section, and the
answer section after address sampling. The SOA condition is where RFC 2308 §3's negative
TTL and FBDNS's stored TTL agree (`DnsTest.soa_ttl_not_minimum`). -/
theorem serve_conforms {cfg : Config} {sample : Sampler} {s : Store} {sel : Selector} {q : Query}
    {loc : LocId} {scope0 : Nat} (pol : CnameRcode) (hsel : sel q.qname = some (loc, scope0))
    (hS : ZoneOk s loc) (hq : QueryOk (zoneOf s loc) q.qname) (hds : q.qtype ≠ RRType.DS)
    (hV : ValidSampler sample) (hk : 1 ≤ cfg.maxAns)
    (hsoa : ∀ r ∈ zoneOf s loc, r.rtype = RRType.SOA → ∃ m, r.data = .soa m ∧ r.ttl ≤ m)
    (hnr : ∀ apex rrs, lookup (zoneOf s loc) q.qname q.qtype = .found apex rrs →
      restartAt q.qtype rrs = none) :
    ∃ r, respond pol (zoneOf s loc) q.qname q.qtype = .response r ∧
      serve cfg sample s sel q = .reply r.rcode r.aa (arrange sample cfg.maxAns r.answer) r.authority := by
  unfold serve respond
  rw [hsel]
  simp only
  rw [step_conforms hS hq hds, chain]
  cases hl : lookup (zoneOf s loc) q.qname q.qtype with
  | refused => exact ⟨_, rfl, by simp [Lookup.toStep, arrange_nil hV]⟩
  | referral c =>
    refine ⟨_, rfl, ?_⟩
    simp [Lookup.toStep, arrange_nil hV, getNs_eq s loc (cut_head hS (lookup_referral hl))]
  | nxdomain apex =>
    refine ⟨_, rfl, ?_⟩
    have ha := lookup_nxdomain hl
    have hidle : chaseLoop cfg sample s sel q scope0 cfg.maxHops [] [] = some [] :=
      chaseLoop_idle fun r t e => by cases e
    simp [Lookup.toStep, arrange_nil hV, hidle,
      findSoa_eq (cut_head hS (hS.apexHasNs apex ha)) hsoa]
  | found apex rrs =>
    have ha := (lookup_found hl).1
    have hr := hnr apex rrs hl
    refine ⟨_, by simp only [hr]; rfl, ?_⟩
    simp only [Lookup.toStep, List.nil_append]
    have hidle : ∀ (hc : q.qtype ≠ RRType.CNAME ∧ q.qtype ≠ RRType.ANY),
        chaseLoop cfg sample s sel q scope0 cfg.maxHops
          (arrange sample cfg.maxAns (rrs.map fun r => { r with owner := q.qname }))
          (arrange sample cfg.maxAns (rrs.map fun r => { r with owner := q.qname })) =
        some (arrange sample cfg.maxAns (rrs.map fun r => { r with owner := q.qname })) := by
      intro hc
      apply chaseLoop_idle
      intro r t e hcn hd
      obtain ⟨r0, h0, hc0, hd0⟩ := arrange_single_cname hV (lookup_single hS hl) e hcn
      rw [h0] at hr
      simp [restartAt, hc0, hd0, hd, hc.1, hc.2] at hr
    have hE : (arrange sample cfg.maxAns (rrs.map fun r => { r with owner := q.qname })).isEmpty =
        rrs.isEmpty := by
      cases h : rrs.isEmpty
      · cases h' : (arrange sample cfg.maxAns (rrs.map fun r => { r with owner := q.qname })).isEmpty
        · rfl
        · rw [List.isEmpty_iff, arrange_eq_nil hV hk, List.map_eq_nil_iff] at h'
          rw [h'] at h; cases h
      · rw [List.isEmpty_iff] at h; subst h; simp [arrange_nil hV]
    have hsoa' := findSoa_eq (cut_head hS (hS.apexHasNs apex ha)) hsoa
    split
    · rename_i heq
      split at heq
      · rename_i hC; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hC
        rw [hidle ⟨hC.1.2, hC.2⟩] at heq; cases heq
      · cases heq
    · rename_i ans' heq
      split at heq
      · rename_i hC; simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hC
        rw [hidle ⟨hC.1.2, hC.2⟩] at heq; cases heq; simp [hE, hsoa']
      · cases heq; simp [hE, hsoa']

/-- AA is set exactly when FBDNS answered from a zone apex it holds (RFC 1035 §4.1.1): never on
REFUSED or a referral. -/
theorem serve_aa {cfg : Config} {sample : Sampler} {s : Store} {sel : Selector} {q : Query}
    {rc : Nat} {aa : Bool} {ans auth : List RR} (h : serve cfg sample s sel q = .reply rc aa ans auth) :
    aa = true ↔ ∃ loc scope0 cut rrs rcode, sel q.qname = some (loc, scope0) ∧
      step sample cfg.maxAns s loc q.qname q.qtype = .answer cut rrs rcode := by
  unfold serve at h
  split at h
  · cases h
  · rename_i loc scope0 hsel
    split at h
    · cases h; simp [hsel]; intro _ _ _ e; simp_all
    · cases h
    · cases h; simp [hsel]; intro _ _ _ e; simp_all
    · rename_i cut rrs rcode hst
      refine ⟨fun _ => ⟨loc, scope0, cut, rrs, rcode, hsel, hst⟩, fun _ => ?_⟩
      have key : ∀ o : Option (List RR), (match o with
          | none => Outcome.silent RCode.servFail
          | some ans => Outcome.reply rcode true ans (if ans.isEmpty then findSoa s loc cut else [])) =
          Outcome.reply rc aa ans auth → aa = true := by
        intro o ho; cases o <;> simp at ho; exact ho.2.1
      exact key _ h

/-! ### CNAME chasing (RFC 1034 §3.6.2, §4.3.2 step 3a) -/

theorem chaseHop_eq {cfg : Config} {sample : Sampler} {s : Store} {sel : Selector} {q : Query}
    {loc : LocId} {scope0 : Nat} (hsel : ∀ n, sel n = some (loc, scope0)) (hds : q.qtype ≠ RRType.DS)
    (t : Name) : chaseHop cfg sample s sel q scope0 t =
      match step sample cfg.maxAns s loc t q.qtype with
      | .answer _ ans _ => .records ans
      | _ => .stop := by
  have hds' : decide (q.qtype = RRType.DS) = false := by simpa using hds
  unfold chaseHop step
  rw [hsel t]
  simp only [bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ite_false, hds']
  obtain ⟨ns, auth, cut⟩ := isAuthoritative s loc t
  cases ns <;> cases auth <;> rfl

private theorem referralNs_ne_nil {z : Zone} {c : Name} (h : isCut z c = true) : referralNs z c ≠ [] := by
  unfold referralNs isCut at *
  intro e; rw [filter_nil_iff] at e
  obtain ⟨r, hr, hn⟩ := List.any_eq_true.mp h; exact e r hr hn

private theorem negativeSoa_ne_nil {z : Zone} {a : Name} (h : isApex z a = true) : negativeSoa z a ≠ [] := by
  unfold negativeSoa isApex at *
  obtain ⟨r, hr, hn⟩ := List.any_eq_true.mp h
  cases e : (rrsAt z a).filter (fun r => decide (r.rtype = RRType.SOA)) with
  | nil => rw [filter_nil_iff] at e; exact absurd hn (e r hr)
  | cons x xs => simp

private theorem restartAt_some {qtype : UInt16} {rrs : List RR} {t : Name}
    (h : restartAt qtype rrs = some t) :
    ∃ r0 rest, rrs = r0 :: rest ∧ r0.rtype = RRType.CNAME ∧ r0.data = .target t ∧
      qtype ≠ RRType.CNAME ∧ qtype ≠ RRType.ANY := by
  match rrs, h with
  | r0 :: rest, h =>
    simp only [restartAt] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      split at h
      · cases h; exact ⟨r0, rest, rfl, hc.1.1.1, ‹_›, hc.1.1.2, hc.1.2⟩
      · cases h
    · cases h

private theorem arrange_cname {sample : Sampler} (hV : ValidSampler sample) (k : Nat) {c : RR}
    (hc : c.rtype = RRType.CNAME) : arrange sample k [c] = [c] := by
  simp [arrange, hc, RRType.CNAME, RRType.A, RRType.AAAA, sample_nil hV]

private theorem selectAt_mem {z : Zone} {node : Name} {qtype : UInt16} {r : RR}
    (h : r ∈ selectAt z node qtype) : r ∈ z := by
  simp only [selectAt] at h
  split at h <;> exact (List.mem_filter.mp (List.mem_filter.mp h).1).1

private theorem lookup_mem {z : Zone} {q apex : Name} {qtype : UInt16} {rrs : List RR}
    (hl : lookup z q qtype = .found apex rrs) : ∀ x ∈ rrs, x ∈ z := by
  intro x hx
  rcases (lookup_found hl).2 with hnil | ⟨node, hnode⟩
  · rw [hnil] at hx; cases hx
  · rw [hnode] at hx; exact (List.mem_filter.mp (selectAt_mem hx)).1

/-- The chasing loop against the RFC restart, from a restart at `t` onward. -/
theorem chaseLoop_conforms {cfg : Config} {sample : Sampler} {s : Store} {sel : Selector}
    {q : Query} {loc : LocId} {scope0 : Nat} (pol : CnameRcode) (hS : ZoneOk s loc)
    (hsel : ∀ n, sel n = some (loc, scope0)) (hV : ValidSampler sample) (hk : 1 ≤ cfg.maxAns)
    (hqt : q.qtype ≠ RRType.DS ∧ q.qtype ≠ RRType.CNAME ∧ q.qtype ≠ RRType.ANY)
    (hT : ∀ t, (∃ r ∈ zoneOf s loc, r.rtype = RRType.CNAME ∧ r.data = .target t) →
      QueryOk (zoneOf s loc) t) :
    ∀ (f fm : Nat) (seen : List Name) (acc : List RR) (c : RR) (t : Name) (r : Response),
    f ≤ fm + 1 → c.rtype = RRType.CNAME → c.data = .target t →
    (∀ m, acc.any (fun x => decide (x.owner = m)) = true ↔ m ∈ seen) → t ∉ seen → seen ≠ [] →
    QueryOk (zoneOf s loc) t → chain pol (zoneOf s loc) q.qtype f seen acc t = .response r →
    r.authority = [] →
    r.rcode = RCode.noError ∧ r.aa = true ∧ ∃ pre last, r.answer = acc ++ pre ++ last ∧
      chaseLoop cfg sample s sel q scope0 (fm + 1) acc [c] =
        some (acc ++ pre ++ arrange sample cfg.maxAns last)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, hch, _ => by simp [chain] at hch
  | f + 1, fm, seen, acc, c, t, r, hf, hc, hd, hinv, hfresh, hne, hq, hch, hauth => by
    have hcyc : acc.any (fun x => decide (x.owner = t)) = false := by
      cases h : acc.any (fun x => decide (x.owner = t))
      · rfl
      · exact absurd ((hinv t).mp h) hfresh
    have hfirst : seen.isEmpty = false := by
      cases seen with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    have hloop : chaseLoop cfg sample s sel q scope0 (fm + 1) acc [c] =
        match chaseHop cfg sample s sel q scope0 t with
        | .stop => some acc
        | .records rrs => chaseLoop cfg sample s sel q scope0 fm (acc ++ rrs) rrs := by
      have hc' : (!decide (c.rtype = RRType.CNAME)) = false := by simp only [hc, decide_true, Bool.not_true]
      conv => lhs; unfold chaseLoop
      simp only [hc', Bool.false_eq_true, ite_false, hd, hcyc]
      rfl
    rw [hloop, chaseHop_eq hsel hqt.1, step_conforms hS hq hqt.1]
    unfold chain at hch
    simp only [hfirst, Bool.false_eq_true, ite_false, Bool.false_or] at hch
    cases hl : lookup (zoneOf s loc) t q.qtype with
    | refused =>
      rw [hl] at hch; cases hch
      exact ⟨rfl, rfl, [], [], by simp only [List.append_nil],
        by simp only [Lookup.toStep, arrange_nil hV, List.append_nil]⟩
    | referral c' =>
      rw [hl] at hch; cases hch
      exact absurd hauth (referralNs_ne_nil (lookup_referral hl))
    | nxdomain apex =>
      rw [hl] at hch; cases hch
      exact absurd hauth (negativeSoa_ne_nil (lookup_nxdomain hl))
    | found apex rrs =>
      rw [hl] at hch
      dsimp only at hch
      simp only [Lookup.toStep]
      have ha := (lookup_found hl).1
      cases hrs : restartAt q.qtype rrs with
      | none =>
        rw [hrs] at hch; cases hch
        have hrne : rrs ≠ [] := by
          intro e; simp [e] at hauth; exact negativeSoa_ne_nil ha hauth
        refine ⟨rfl, rfl, [], rrs.map fun x => { x with owner := t }, by simp, ?_⟩
        rw [chaseLoop_idle]
        · simp
        · intro r1 t1 e hcn hd1
          obtain ⟨r0, h0, hc0, hd0⟩ := arrange_single_cname hV (lookup_single hS hl) e hcn
          rw [h0] at hrs
          simp [restartAt, hc0, hd0, hd1, hqt.2.1, hqt.2.2] at hrs
      | some t' =>
        rw [hrs] at hch
        dsimp only at hch
        obtain ⟨r0, rest, h0r, hc0, hd0, -, -⟩ := restartAt_some hrs
        have h0 : rrs = [r0] :=
          lookup_single hS hl r0 (by rw [h0r]; exact List.mem_cons_self ..) hc0
        by_cases hmem : ((t :: seen).any fun m => decide (m = t')) = true
        · simp only [hmem, ↓reduceIte] at hch; cases hch
        · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hch
          have hnot' : t' ∉ t :: seen := fun h => hmem (List.any_eq_true.mpr ⟨t', h, by simp⟩)
          subst h0
          cases fm with
          | zero =>
            have hf0 : f = 0 := by omega
            subst hf0; simp [chain] at hch
          | succ fm' =>
              have hq' : QueryOk (zoneOf s loc) t' :=
                hT t' ⟨r0, lookup_mem hl r0 (List.mem_singleton_self r0), hc0, hd0⟩
              have hinv' : ∀ m, (acc ++ [{ r0 with owner := t }]).any (fun x => decide (x.owner = m)) = true ↔
                  m ∈ t :: seen := by
                intro m
                rw [List.any_append, Bool.or_eq_true, hinv m, List.mem_cons]
                simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
                constructor
                · rintro (h | h)
                  · exact Or.inr h
                  · exact Or.inl h.symm
                · rintro (h | h)
                  · exact Or.inr h.symm
                  · exact Or.inl h
              obtain ⟨hrc, haa, pre, last, hans, hm⟩ := chaseLoop_conforms pol hS hsel hV hk hqt hT
                f fm' (t :: seen) (acc ++ [{ r0 with owner := t }]) { r0 with owner := t }
                t' r (by omega) hc0 hd0 hinv' hnot' (List.cons_ne_nil _ _) hq' hch hauth
              refine ⟨hrc, haa, { r0 with owner := t } :: pre, last,
                by rw [hans]; simp only [List.append_assoc, List.cons_append, List.nil_append], ?_⟩
              simp only [List.map_cons, List.map_nil]
              rw [arrange_cname hV cfg.maxAns
                (c := { owner := t, rtype := r0.rtype, ttl := r0.ttl, data := r0.data }) hc0, hm]
              simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- **Conformance of a CNAME chain.** With chasing on and one location for every name, if the
RFC restart within FBDNS's hop budget ends in a positive answer, or leaves the held zones, FBDNS
sends that RFC response; only the last name's address records are sampled. The negative and
referral endings differ (`DnsTest.chain_target_nxdomain`, `DnsTest.chain_target_delegated`). -/
theorem serve_chain_conforms {cfg : Config} {sample : Sampler} {s : Store} {sel : Selector}
    {q : Query} {loc : LocId} {scope0 : Nat} (pol : CnameRcode) (hS : ZoneOk s loc)
    (hsel : ∀ n, sel n = some (loc, scope0)) (hon : cfg.cnameChasing = true)
    (hscope : q.ecs = false ∨ scope0 = 0) (hV : ValidSampler sample) (hk : 1 ≤ cfg.maxAns)
    (hqt : q.qtype ≠ RRType.DS ∧ q.qtype ≠ RRType.CNAME ∧ q.qtype ≠ RRType.ANY)
    (hq : QueryOk (zoneOf s loc) q.qname)
    (hT : ∀ t, (∃ r ∈ zoneOf s loc, r.rtype = RRType.CNAME ∧ r.data = .target t) →
      QueryOk (zoneOf s loc) t) {r : Response}
    (hch : chain pol (zoneOf s loc) q.qtype (cfg.maxHops + 1) [] [] q.qname = .response r)
    (hauth : r.authority = []) :
    ∃ pre last, r.answer = pre ++ last ∧
      serve cfg sample s sel q = .reply r.rcode r.aa (pre ++ arrange sample cfg.maxAns last) r.authority := by
  have hcond : (cfg.cnameChasing && (!q.ecs || scope0 == 0) && !decide (q.qtype = RRType.CNAME) &&
      !decide (q.qtype = RRType.ANY)) = true := by
    have h1 : (!q.ecs || scope0 == 0) = true := by
      rcases hscope with h | h
      · rw [h]; rfl
      · rw [h]; cases q.ecs <;> rfl
    rw [hon, h1, decide_eq_false hqt.2.1, decide_eq_false hqt.2.2]; rfl
  unfold serve
  rw [hsel q.qname]
  simp only
  rw [step_conforms hS hq hqt.1]
  unfold chain at hch
  simp only [List.isEmpty_nil, ite_true, Bool.true_or] at hch
  cases hl : lookup (zoneOf s loc) q.qname q.qtype with
  | refused =>
    rw [hl] at hch; cases hch
    exact ⟨[], [], rfl, by simp [Lookup.toStep, arrange_nil hV]⟩
  | referral c =>
    rw [hl] at hch; cases hch; exact absurd hauth (referralNs_ne_nil (lookup_referral hl))
  | nxdomain apex =>
    rw [hl] at hch; cases hch; exact absurd hauth (negativeSoa_ne_nil (lookup_nxdomain hl))
  | found apex rrs =>
    rw [hl] at hch
    dsimp only at hch
    have ha := (lookup_found hl).1
    simp only [Lookup.toStep, hcond, ite_true]
    cases hrs : restartAt q.qtype rrs with
    | none =>
      rw [hrs] at hch; cases hch
      have hrne : rrs ≠ [] := by
        intro e; simp [e] at hauth; exact negativeSoa_ne_nil ha hauth
      refine ⟨[], rrs.map fun x => { x with owner := q.qname }, by simp, ?_⟩
      rw [chaseLoop_idle]
      · have hne : (arrange sample cfg.maxAns (rrs.map fun x => { x with owner := q.qname })).isEmpty
            = false := by
          cases h : (arrange sample cfg.maxAns (rrs.map fun x => { x with owner := q.qname })).isEmpty
          · rfl
          · rw [List.isEmpty_iff, arrange_eq_nil hV hk, List.map_eq_nil_iff] at h; exact absurd h hrne
        simp [hne, hrne]
      · intro r1 t1 e hcn hd1
        obtain ⟨r0, h0, hc0, hd0⟩ := arrange_single_cname hV (lookup_single hS hl) e hcn
        rw [h0] at hrs
        simp [restartAt, hc0, hd0, hd1, hqt.2.1, hqt.2.2] at hrs
    | some t =>
      rw [hrs] at hch
      dsimp only at hch
      obtain ⟨r0, rest, h0r, hc0, hd0, -, -⟩ := restartAt_some hrs
      have h0 : rrs = [r0] :=
        lookup_single hS hl r0 (by rw [h0r]; exact List.mem_cons_self ..) hc0
      by_cases hmem' : ([q.qname].any fun m => decide (m = t)) = true
      · simp only [hmem', ↓reduceIte] at hch; cases hch
      · simp only [hmem', Bool.false_eq_true, ↓reduceIte] at hch
        have hmem : t ∉ [q.qname] := fun h => hmem' (List.any_eq_true.mpr ⟨t, h, by simp⟩)
        subst h0
        have hq' : QueryOk (zoneOf s loc) t :=
          hT t ⟨r0, lookup_mem hl r0 (List.mem_singleton_self r0), hc0, hd0⟩
        cases hfm : cfg.maxHops with
        | zero => rw [hfm] at hch; simp [chain] at hch
        | succ fm =>
          rw [hfm] at hch
          have hinv : ∀ m, [{ r0 with owner := q.qname }].any (fun x => decide (x.owner = m)) = true ↔
              m ∈ [q.qname] := by
            intro m
            simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq, List.mem_singleton]
            exact ⟨fun h => h.symm, fun h => h.symm⟩
          obtain ⟨hrc, haa, pre, last, hans, hm⟩ := chaseLoop_conforms pol hS hsel hV hk hqt hT
            (fm + 1) fm [q.qname] [{ r0 with owner := q.qname }] { r0 with owner := q.qname } t r
            (Nat.le_refl _) hc0 hd0 hinv hmem (by simp) hq' (by simpa using hch) hauth
          refine ⟨{ r0 with owner := q.qname } :: pre, last, by simp [hans], ?_⟩
          simp only [List.map_cons, List.map_nil]
          rw [arrange_cname hV cfg.maxAns
            (c := { owner := q.qname, rtype := r0.rtype, ttl := r0.ttl, data := r0.data }) hc0, hm]
          simp [hrc, haa, hauth]

end Dns
