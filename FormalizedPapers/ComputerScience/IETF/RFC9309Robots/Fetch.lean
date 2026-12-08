/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Std

/-!
RFC 9309 §§2.3–2.5: https://www.rfc-editor.org/rfc/rfc9309.html
Errata https://www.rfc-editor.org/errata/rfc9309 checked 2026-11-14:
7124, 7128, 7995, 8895 are Reported, not adopted here; 8895 concerns parent parsing.
Application supplies validated URI components, actual redirect/download facts and parsed rules.
Equality is exact component equality: URI parsing/normalization, HTTP/TLS/DNS and RFC 9111
are outside this model. In particular, no default-port or case normalization is inferred.
-/
set_option autoImplicit false

namespace Robots.Fetch

variable {Payload : Type}

/-- Application-validated URI components; no parsing or normalization is performed. -/
structure Authority where
  /-- Host, exactly as the application validated it. -/
  host : String
  /-- Explicit port, if any; a default port is never inferred. -/
  port : Option String := none
  /-- User information, if any. -/
  userInfo : Option String := none
  deriving DecidableEq, Repr

/-- A URI origin: scheme and optional authority, compared component by component. -/
structure Origin where
  /-- URI scheme. -/
  scheme : String
  /-- Authority, absent for URIs without one. -/
  authority : Option Authority
  deriving DecidableEq, Repr

/-- A URI as validated components: origin, serialized path and optional query. -/
structure URI where
  /-- Origin of the URI. -/
  origin : Origin
  /-- Serialized path. -/
  path : String
  /-- Serialized query, if any. -/
  query : Option String := none
  deriving DecidableEq, Repr

/-- RFC 9309 §2.3: scheme:[//authority]/robots.txt, retaining the authority's port. -/
def robotsURI (o : Origin) : URI := ⟨o, "/robots.txt", none⟩

/-- Serialization of validated components only; explicit ports are never elided. -/
def robotsURIText (o : Origin) : String :=
  o.scheme ++ ":" ++ (match o.authority with
    | none => ""
    | some a => "//" ++ (a.userInfo.map (· ++ "@")).getD "" ++ a.host ++
        (a.port.map (":" ++ ·)).getD "") ++ "/robots.txt"

/-- Server publication facts, not a UTF-8 validator or a prerequisite for parsing downloads. -/
structure Publication where
  /-- Where the file is published. -/
  location : URI
  /-- Whether the server publishes the file UTF-8 encoded. -/
  utf8Encoded : Bool
  /-- Normalized lowercase base media type, such as `text/plain`. -/
  mediaType : String

/-- §2.3: the file is published at the origin's `/robots.txt`, UTF-8 encoded, as `text/plain`.
The RFC prints the location as `scheme:[//authority]/robots.txt`, with the authority optional. -/
def Publication.Conforms (p : Publication) (o : Origin) : Prop :=
  p.location = robotsURI o ∧ p.utf8Encoded = true ∧ p.mediaType = "text/plain"

theorem robotsURI_origin (o : Origin) : (robotsURI o).origin = o := rfl

/-- Following >=5 redirects implements the SHOULD. Reasonableness of the positive outage
threshold is an application judgment, not a claim that every positive duration is reasonable. -/
structure Config where
  /-- Maximum number of redirects followed (§2.3.1.2). -/
  redirectLimit : Nat
  atLeastFive : 5 ≤ redirectLimit
  /-- Seconds of continuous unreachability after which the long-outage action applies (§2.3.1.4). -/
  longOutageSeconds : Nat
  positiveThreshold : 0 < longOutageSeconds
  /-- Optional parsing limit in bytes; an imposed limit is at least 500 KiB (§2.5). -/
  parsingCap : Option { n : Nat // 512000 ≤ n }

/-- Thirty days is an example (§2.3.1.4), not a mandated timeout. -/
def exampleConfig : Config :=
  ⟨5, by decide, 30 * 86400, by decide, some ⟨512000, by decide⟩⟩

/-- Retrieval failure classes: unavailable (§2.3.1.3, HTTP 4xx) or unreachable (§2.3.1.4, HTTP 5xx
and network errors). -/
inductive Failure where
  | unavailable | unreachable
  deriving DecidableEq, Repr

/-- Only HTTP error classes; all other outcomes need separate application facts.
In particular, 304 is neither a redirect nor a downloaded rule payload. -/
def httpFailure (status : Nat) : Option Failure :=
  if 400 ≤ status ∧ status < 500 then some .unavailable
  else if 500 ≤ status ∧ status < 600 then some .unreachable else none

theorem http304_not_failure : httpFailure 304 = none := by decide

/-- Rules downloaded for an origin. -/
structure Rules (Payload : Type) where
  /-- The origin whose `/robots.txt` was requested. -/
  origin : Origin
  /-- The parsed rules. -/
  payload : Payload
  deriving DecidableEq, Repr

/-- A retrieval in progress. -/
structure Attempt where
  /-- The origin whose rules are requested; redirects never change it. -/
  initial : Origin
  /-- The URI currently being fetched. -/
  current : URI
  /-- Number of redirects followed so far. -/
  followed : Nat
  deriving DecidableEq, Repr

/-- The first attempt: fetch the origin's `/robots.txt`, with no redirects followed. -/
def start (o : Origin) : Attempt := ⟨o, robotsURI o, 0⟩

/-- `downloaded` contains ALL parseable rules from the parent's line-wise parse (§2.3.1.5).
`redirect` asserts an actual redirect to a resolved target, not merely a 3xx status.
Network errors are supplied as `failed .unreachable`; HTTP errors use `httpFailure`. -/
inductive Event (Payload : Type) where
  | downloaded (payload : Payload)
  | redirect (target : URI)
  | failed (reason : Failure)

/-- The state of a retrieval: pending, rules fetched, or failed for an origin. -/
inductive Outcome (Payload : Type) where
  | pending (attempt : Attempt)
  | fetched (rules : Rules Payload)
  | failed (origin : Origin) (reason : Failure)
  deriving DecidableEq, Repr

/-- The bound is tested ONLY on another redirect: a download after exactly five succeeds. -/
def step (c : Config) (a : Attempt) : Event Payload → Outcome Payload
  | .downloaded p => .fetched ⟨a.initial, p⟩
  | .failed f => .failed a.initial f
  | .redirect target =>
      if a.followed < c.redirectLimit then
        .pending ⟨a.initial, target, a.followed + 1⟩
      else .failed a.initial .unavailable

/-- The origin a retrieval outcome belongs to. -/
def Outcome.origin : Outcome Payload → Origin
  | .pending a => a.initial
  | .fetched r => r.origin
  | .failed o _ => o

theorem step_origin (c : Config) (a : Attempt) (e : Event Payload) :
    (step c a e).origin = a.initial := by
  cases e with
  | redirect target =>
      by_cases h : a.followed < c.redirectLimit <;> simp [step, h, Outcome.origin]
  | _ => rfl

/-- Consume supplied retrieval observations, stopping at the first terminal outcome. -/
def run (c : Config) : Outcome Payload → List (Event Payload) → Outcome Payload
  | s, [] => s
  | .pending a, e :: es => run c (step c a e) es
  | s, _ :: _ => s

theorem run_origin (c : Config) (s : Outcome Payload) (es : List (Event Payload)) :
    (run c s es).origin = s.origin := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
      cases s with
      | pending a => exact (ih (step c a e)).trans (step_origin c a e)
      | fetched _ => rfl
      | failed _ _ => rfl

theorem step_pending_bound (c : Config) (a b : Attempt) (e : Event Payload)
    (h : step c a e = .pending b) :
    b.followed = a.followed + 1 ∧ b.followed ≤ c.redirectLimit := by
  cases e with
  | redirect target =>
      by_cases hr : a.followed < c.redirectLimit
      · simp only [step, ite_eq_left hr, Outcome.pending.injEq] at h
        cases h
        exact ⟨rfl, Nat.succ_le_of_lt hr⟩
      · simp [step, hr] at h
  | downloaded _ => cases h
  | failed _ => cases h

/-- An access policy: allow everything, deny everything, or apply parsed rules. -/
inductive Policy (Payload : Type) where
  | allowAll | denyAll | rules (payload : Payload)
  deriving DecidableEq, Repr

/-- An access policy and the origin it applies to. -/
structure Decision (Payload : Type) where
  /-- The origin the policy applies to. -/
  origin : Origin
  /-- The access policy. -/
  policy : Policy Payload
  deriving DecidableEq, Repr

/-- No `/robots.txt` override of complete-disallow. The parent's matcher implements implicit
allow only INSIDE `rules`; extending it to `denyAll` conflicts with strict §2.3.1.4. -/
def evaluate (d : Decision Payload) (u : URI) (matchRules : Payload → URI → Bool) : Option Bool :=
  if u.origin = d.origin then some (match d.policy with
    | .allowAll => true | .denyAll => false | .rules p => matchRules p u)
  else none

theorem different_origin (d : Decision Payload) (u : URI) (m : Payload → URI → Bool)
    (h : u.origin ≠ d.origin) : evaluate d u m = none := by
  simp [evaluate, h]

/-- A cached retrieval result and its age. -/
structure Cache (Payload : Type) where
  /-- The cached rules and their origin. -/
  rules : Rules Payload
  /-- Age of the entry in seconds. -/
  ageSeconds : Nat
  deriving DecidableEq, Repr

/-- §2.4 recommendation, not an access permission or an implementation of RFC 9111. -/
def Cache.Recommended (entry : Cache Payload) (unreachable : Bool) : Prop :=
  entry.ageSeconds ≤ 86400 ∨ unreachable = true

/-- The rules of a cache entry for the same origin; a missing or foreign-origin entry denies
everything. -/
def cachedPolicy (o : Origin) (cache : Option (Cache Payload)) : Policy Payload :=
  match cache with
  | some entry => if entry.rules.origin = o then .rules entry.rules.payload else .denyAll
  | none => .denyAll

/-- Both choices are permitted by the unavailable MAY; allow is not mandatory. -/
def unavailablePolicy (allow : Bool) : Policy Payload := if allow then .allowAll else .denyAll

/-- What to do once an unreachable outage reaches the long-outage threshold (§2.3.1.4): keep
denying, treat the file as unavailable, or use cached rules. -/
inductive LongOutageAction where
  | keepDenying | assumeUnavailable | useCached
  deriving DecidableEq, Repr

/-- Strict §2.3.1.4 reading; `elapsed` is continuous undefined time in seconds.
No cached allow before the configured long-outage boundary. At/after it, the explicit MAY
action applies; missing/wrong-origin cache denies. -/
def strictFailure (c : Config) (o : Origin) (reason : Failure) (elapsed : Nat)
    (allowUnavailable : Bool) (action : LongOutageAction) (cache : Option (Cache Payload)) :
    Decision Payload := ⟨o, match reason with
  | .unavailable => unavailablePolicy allowUnavailable
  | .unreachable =>
      if elapsed < c.longOutageSeconds then .denyAll else
        match action with
        | .keepDenying => .denyAll
        | .assumeUnavailable => unavailablePolicy allowUnavailable
        | .useCached => cachedPolicy o cache⟩

theorem strict_short_outage (c : Config) (o : Origin) (elapsed : Nat) (allow : Bool)
    (action : LongOutageAction) (cache : Option (Cache Payload))
    (h : elapsed < c.longOutageSeconds) :
    (strictFailure c o .unreachable elapsed allow action cache).policy = .denyAll := by
  simp [strictFailure, h]

/-- ALTERNATIVE interpretation of the tension with §2.4: use cached rules during a short
unreachable outage. This is NOT claimed to satisfy strict §2.3.1.4 complete-disallow. -/
def cacheFirstAlternative (c : Config) (o : Origin) (reason : Failure) (elapsed : Nat)
    (allow : Bool) (action : LongOutageAction) (cache : Option (Cache Payload)) :
    Decision Payload :=
  if reason = .unreachable ∧ elapsed < c.longOutageSeconds then ⟨o, cachedPolicy o cache⟩
  else strictFailure c o reason elapsed allow action cache

/-- The strict interpretation is the default bridge from retrieval to access decisions. -/
def decideOutcome (c : Config) (elapsed : Nat) (allow : Bool) (action : LongOutageAction)
    (cache : Option (Cache Payload)) : Outcome Payload → Option (Decision Payload)
  | .pending _ => none
  | .fetched r => some ⟨r.origin, .rules r.payload⟩
  | .failed o f => some (strictFailure c o f elapsed allow action cache)

/-- Optional §2.5 cap: a byte budget, not an octet parser or a line-splitting algorithm. -/
def parsingBytes (c : Config) (available : Nat) : Nat :=
  match c.parsingCap with | none => available | some cap => min available cap.val

theorem parsing_bounds (c : Config) (n : Nat) :
    min n 512000 ≤ parsingBytes c n ∧ parsingBytes c n ≤ n := by
  unfold parsingBytes
  cases c.parsingCap with
  | none => exact ⟨Nat.min_le_left _ _, Nat.le_refl _⟩
  | some cap =>
      exact ⟨Nat.le_min.mpr ⟨Nat.min_le_left _ _,
        Nat.le_trans (Nat.min_le_right _ _) cap.property⟩, Nat.min_le_left _ _⟩

theorem redirects_before_five (c : Config) (a : Attempt) (target : URI)
    (h : a.followed < 5) :
    step c a (.redirect target : Event Payload) =
      .pending ⟨a.initial, target, a.followed + 1⟩ := by
  have bound : a.followed < c.redirectLimit := Nat.lt_of_lt_of_le h c.atLeastFive
  simp [step, bound]

theorem parsing_cap_bound (c : Config) (cap : { n : Nat // 512000 ≤ n })
    (h : c.parsingCap = some cap) (n : Nat) : parsingBytes c n ≤ cap.val := by
  simp only [parsingBytes, h]
  exact Nat.min_le_right _ _

theorem old_cache_requires_unreachable (entry : Cache Payload) (unreachable : Bool)
    (old : 86400 < entry.ageSeconds) (h : entry.Recommended unreachable) :
    unreachable = true := by
  rcases h with young | failure
  · exact False.elim (Nat.not_le_of_gt old young)
  · exact failure

theorem deny_includes_robots (o : Origin) (m : Payload → URI → Bool) :
    evaluate ⟨o, .denyAll⟩ (robotsURI o) m = some false := by
  simp [evaluate, robotsURI]

theorem foreign_cache_denied (o : Origin) (entry : Cache Payload)
    (h : entry.rules.origin ≠ o) : cachedPolicy o (some entry) = .denyAll := by
  simp [cachedPolicy, h]

end Robots.Fetch
