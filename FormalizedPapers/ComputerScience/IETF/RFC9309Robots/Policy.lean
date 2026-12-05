/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Parser
import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Pattern

/-!
# Agent selection and rule precedence

Exact ASCII-insensitive product-token matching is used. All explicit matches are merged;
all wildcard groups are merged only when there is no explicit group, even an empty one.
Specificity counts the normalized pattern's serialized octets, including `*` and terminal
`$`; it does not count the number of input octets consumed by a wildcard. Allow wins every
maximum-specificity tie. These choices are recorded separately from RFC MUST/SHOULD wording.
-/

set_option autoImplicit false

namespace Robots

/-- Explicit matching interpretations; the defaults are the recommended reference profile. -/
structure MatchPolicy where
  /-- How percent escapes are normalized before comparison. -/
  percent : PercentPolicy := .canonical
  /-- Case-sensitive comparison; `false` folds every ASCII letter, including hex digits in escapes. -/
  caseSensitive : Bool := true
  /-- Whether an empty pattern matches every path; by default empty patterns are ignored. -/
  emptyPatternMatches : Bool := false
  deriving DecidableEq, Repr

/-- Case-sensitive matching, canonical escapes, ignored empty patterns, allow-on-tie. -/
def recommendedMatching : MatchPolicy := {}

/-- Literal URI-only percent decoding and the empty-prefix reading of empty patterns. -/
def literalMatching : MatchPolicy := { percent := .uriOnly, emptyPatternMatches := true }

private def foldAtom : Atom → Atom
  | .literal b => .literal (foldAscii b)
  | a => a

/-- Whether a rule's pattern matches, before comparing its specificity with other rules. -/
def ruleMatches (policy : MatchPolicy) (r : Rule) (uri : List UInt8) : Bool :=
  let pattern := compilePattern policy.percent r.pattern
  let path := normalizeUri policy.percent uri
  (policy.emptyPatternMatches || !r.pattern.isEmpty) &&
    if policy.caseSensitive then matchPattern pattern path
    else matchPattern (pattern.map foldAtom) (path.map foldAscii)

/-- A positive score distinguishes a matching empty pattern from absence of any matching rule. -/
def ruleScore (policy : MatchPolicy) (allow : Bool) (uri : List UInt8) (r : Rule) : Nat :=
  if r.allow = allow ∧ ruleMatches policy r uri = true then
    (compilePattern policy.percent r.pattern).length + 1
  else 0

/-- Maximum matching specificity for one directive; zero means no matching directive. -/
def bestScore (policy : MatchPolicy) (allow : Bool) (uri : List UInt8) : List Rule → Nat
  | [] => 0
  | r :: rs => max (ruleScore policy allow uri r) (bestScore policy allow uri rs)

/-- The most specific rule wins; allow wins ties, and absence of matches permits access. -/
def rulesAllow (policy : MatchPolicy) (rules : List Rule) (uri : List UInt8) : Bool :=
  decide (bestScore policy false uri rules ≤ bestScore policy true uri rules)

/-- A positive score certifies both the directive kind and an actual match. -/
theorem ruleScore_pos_iff (policy : MatchPolicy) (allow : Bool) (uri : List UInt8) (r : Rule) :
    0 < ruleScore policy allow uri r ↔ r.allow = allow ∧ ruleMatches policy r uri = true := by
  by_cases h : r.allow = allow ∧ ruleMatches policy r uri = true <;> simp [ruleScore, h]

/-- The computed maximum is bounded exactly when every applicable rule score is bounded. -/
theorem bestScore_le_iff (policy : MatchPolicy) (allow : Bool) (uri : List UInt8)
    (rs : List Rule) (n : Nat) :
    bestScore policy allow uri rs ≤ n ↔ ∀ r ∈ rs, ruleScore policy allow uri r ≤ n := by
  induction rs with
  | nil => simp [bestScore]
  | cons r rs ih => simp [bestScore, Nat.max_le, ih]

/-- Every rule's score is bounded by the computed maximum. -/
theorem ruleScore_le_bestScore (policy : MatchPolicy) (allow : Bool) (uri : List UInt8)
    (rs : List Rule) (r : Rule) (hr : r ∈ rs) :
    ruleScore policy allow uri r ≤ bestScore policy allow uri rs :=
  (bestScore_le_iff policy allow uri rs _).mp (Nat.le_refl _) r hr

/-- A positive computed maximum is attained by a real rule in the list. -/
theorem bestScore_witness (policy : MatchPolicy) (allow : Bool) (uri : List UInt8)
    (rs : List Rule) : 0 < bestScore policy allow uri rs →
      ∃ r ∈ rs, ruleScore policy allow uri r = bestScore policy allow uri rs := by
  induction rs with
  | nil => simp [bestScore]
  | cons r rs ih =>
    intro h
    by_cases hhead : bestScore policy allow uri rs ≤ ruleScore policy allow uri r
    · exact ⟨r, by simp, by simp [bestScore, Nat.max_eq_left hhead]⟩
    · have hlt : ruleScore policy allow uri r < bestScore policy allow uri rs :=
        Nat.lt_of_not_ge hhead
      have hpos : 0 < bestScore policy allow uri rs :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
      obtain ⟨w, hw, heq⟩ := ih hpos
      refine ⟨w, by simp [hw], ?_⟩
      simpa [bestScore, Nat.max_eq_right (Nat.le_of_lt hlt)] using heq

/-- Reordering or duplicating rules cannot change the maximum. -/
theorem bestScore_congr (policy : MatchPolicy) (allow : Bool) (uri : List UInt8)
    (xs ys : List Rule) (h : ∀ r, r ∈ xs ↔ r ∈ ys) :
    bestScore policy allow uri xs = bestScore policy allow uri ys := by
  apply Nat.le_antisymm
  · exact (bestScore_le_iff policy allow uri xs _).mpr fun r hr =>
      ruleScore_le_bestScore policy allow uri ys r ((h r).mp hr)
  · exact (bestScore_le_iff policy allow uri ys _).mpr fun r hr =>
      ruleScore_le_bestScore policy allow uri xs r ((h r).mpr hr)

/-- The access decision depends on rules, not their order or multiplicity. -/
theorem rulesAllow_congr (policy : MatchPolicy) (uri : List UInt8)
    (xs ys : List Rule) (h : ∀ r, r ∈ xs ↔ r ∈ ys) :
    rulesAllow policy xs uri = rulesAllow policy ys uri := by
  unfold rulesAllow
  rw [bestScore_congr policy false uri xs ys h, bestScore_congr policy true uri xs ys h]

/-- A second copy of the same rule set has no effect (section 2.2.2 deduplication). -/
theorem rulesAllow_append_self (policy : MatchPolicy) (rs : List Rule) (uri : List UInt8) :
    rulesAllow policy (rs ++ rs) uri = rulesAllow policy rs uri := by
  apply rulesAllow_congr
  intro r
  simp

/-- Permuting a group, or the concatenated matching groups, preserves the decision. -/
theorem rulesAllow_perm (policy : MatchPolicy) (uri : List UInt8)
    {xs ys : List Rule} (h : xs.Perm ys) : rulesAllow policy xs uri = rulesAllow policy ys uri :=
  rulesAllow_congr policy uri xs ys fun _ => h.mem_iff

/-- Access is allowed exactly when every matching disallow is covered by an at-least-as-specific allow. -/
theorem rulesAllow_iff_deny_covered (policy : MatchPolicy) (rs : List Rule) (uri : List UInt8) :
    rulesAllow policy rs uri = true ↔
      ∀ d ∈ rs, d.allow = false → ruleMatches policy d uri = true →
        ∃ a ∈ rs, a.allow = true ∧ ruleMatches policy a uri = true ∧
          (compilePattern policy.percent d.pattern).length ≤
            (compilePattern policy.percent a.pattern).length := by
  constructor
  · intro h d hd hkind hmatch
    have hle : bestScore policy false uri rs ≤ bestScore policy true uri rs := by
      simpa [rulesAllow] using h
    have hpos := (ruleScore_pos_iff policy false uri d).mpr ⟨hkind, hmatch⟩
    have hbound := Nat.le_trans (ruleScore_le_bestScore policy false uri rs d hd) hle
    obtain ⟨a, ha, heq⟩ := bestScore_witness policy true uri rs (Nat.lt_of_lt_of_le hpos hbound)
    have hapos : 0 < ruleScore policy true uri a := by omega
    obtain ⟨haKind, haMatch⟩ := (ruleScore_pos_iff policy true uri a).mp hapos
    refine ⟨a, ha, haKind, haMatch, ?_⟩
    have hdScore : ruleScore policy false uri d =
        (compilePattern policy.percent d.pattern).length + 1 := by simp [ruleScore, hkind, hmatch]
    have haScore : ruleScore policy true uri a =
        (compilePattern policy.percent a.pattern).length + 1 := by simp [ruleScore, haKind, haMatch]
    omega
  · intro h
    apply decide_eq_true_iff.mpr
    apply (bestScore_le_iff policy false uri rs _).mpr
    intro d hd
    by_cases hm : d.allow = false ∧ ruleMatches policy d uri = true
    · obtain ⟨a, ha, haKind, haMatch, hlen⟩ := h d hd hm.1 hm.2
      have hbound := ruleScore_le_bestScore policy true uri rs a ha
      have hdScore : ruleScore policy false uri d =
          (compilePattern policy.percent d.pattern).length + 1 := by simp [ruleScore, hm]
      have haScore : ruleScore policy true uri a =
          (compilePattern policy.percent a.pattern).length + 1 := by simp [ruleScore, haKind, haMatch]
      omega
    · simp [ruleScore, hm]

/-- Groups explicitly naming the crawler; case folding is ASCII and matching is exact. -/
def explicitGroups (token : List UInt8) (groups : List Group) : List Group :=
  groups.filter fun g => g.agents.any fun a => sameAgent a token

/-- All wildcard groups, retained in file order. -/
def wildcardGroups (groups : List Group) : List Group :=
  groups.filter fun g => g.agents.any fun a => decide (a = [0x2a])

/-- A matching empty group suppresses wildcard fallback just like any other explicit match. -/
def selectedGroups (token : List UInt8) (groups : List Group) : List Group :=
  let explicit := explicitGroups token groups
  if explicit.isEmpty then wildcardGroups groups else explicit

/-- Combine the rules of every applicable group before making any access decision. -/
def rulesFor (token : List UInt8) (groups : List Group) : List Rule :=
  (selectedGroups token groups).flatMap Group.rules

/-- REP access under a successfully parsed file; this is not an authorization decision. -/
def allows (policy : MatchPolicy) (token : List UInt8) (groups : List Group)
    (uri : List UInt8) : Bool :=
  if normalizeUri policy.percent uri = octets "/robots.txt" then true
  else rulesAllow policy (rulesFor token groups) uri

/-- End-to-end string API; `none` reports an invalid crawler product token. URI input is path+query. -/
def evaluate (syn : SyntaxPolicy) (policy : MatchPolicy) (token file uri : String) : Option Bool :=
  if validIdentifier (octets token) then
    some (allows policy (octets token) (parse syn file) (octets uri))
  else none

/-- An explicit match prevents wildcard fallback, even when its rules are empty. -/
theorem selectedGroups_of_explicit (token : List UInt8) (groups : List Group)
    (h : (explicitGroups token groups).isEmpty = false) :
    selectedGroups token groups = explicitGroups token groups := by
  simp [selectedGroups, h]

/-- Wildcard groups apply only when there is no explicit matching group. -/
theorem selectedGroups_of_no_explicit (token : List UInt8) (groups : List Group)
    (h : explicitGroups token groups = []) : selectedGroups token groups = wildcardGroups groups := by
  simp [selectedGroups, h]

/-- No rules means no restrictions. -/
theorem rulesAllow_nil (policy : MatchPolicy) (uri : List UInt8) : rulesAllow policy [] uri = true := by
  simp [rulesAllow, bestScore]

/-- Section 2.2.2's implicit allow applies independently of the contents of a fetched ruleset. -/
theorem allows_robots (policy : MatchPolicy) (token : List UInt8) (groups : List Group)
    (uri : List UInt8) (h : normalizeUri policy.percent uri = octets "/robots.txt") :
    allows policy token groups uri = true := by
  simp [allows, h]

end Robots
