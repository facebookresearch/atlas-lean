/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Fetch
import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Policy

/-! Composition of retrieval, line recovery and rule matching. URI components are caller-validated. -/

set_option autoImplicit false

namespace Robots

/-- Section 2.2.1's machine-checkable identification advice. Whether the identification
actually explains the crawler's purpose is a separate, human-assessed recommendation. -/
def identificationRecommended (productToken identification : String) : Prop :=
  validIdentifier (octets productToken) = true ∧
    (octets productToken).IsInfix (octets identification)

/-- Parse a downloaded body with the retrieval configuration's optional byte budget. -/
def parseDownload (syn : SyntaxPolicy) (config : Fetch.Config) (body : List UInt8) : List Group :=
  match config.parsingCap with
  | none => parseBytes syn body
  | some cap => parseLimited syn cap body

/-- Convert only a successful body into rules; redirect and failure facts remain unchanged. -/
def parseEvent (syn : SyntaxPolicy) (config : Fetch.Config) :
    Fetch.Event (List UInt8) → Fetch.Event (List Group)
  | .downloaded body => .downloaded (parseDownload syn config body)
  | .redirect target => .redirect target
  | .failed reason => .failed reason

/-- The matching input includes the serialized query, but no authority or fragment.
The caller supplies a nonempty serialized path and query data, not an absolute URI. -/
def pathAndQuery (uri : Fetch.URI) : List UInt8 :=
  octets (uri.path ++ (uri.query.map ("?" ++ ·)).getD "")

/-- Evaluate a scoped retrieval decision. Invalid product tokens or a foreign origin return
`none`; the implicit robots.txt exception exists only within a fetched/cached ruleset. -/
def evaluateDecision (policy : MatchPolicy) (token : String)
    (decision : Fetch.Decision (List Group)) (uri : Fetch.URI) : Option Bool :=
  if validIdentifier (octets token) then
    Fetch.evaluate decision uri fun groups u => allows policy (octets token) groups (pathAndQuery u)
  else none

/-- The successful-fetch bridge retains all rules produced by the configured parser. -/
theorem download_uses_parsed_rules (syn : SyntaxPolicy) (config : Fetch.Config)
    (attempt : Fetch.Attempt) (body : List UInt8) :
    Fetch.step config attempt (parseEvent syn config (.downloaded body)) =
      .fetched ⟨attempt.initial, parseDownload syn config body⟩ := rfl

/-- No URI from another origin can accidentally use this retrieval decision. -/
theorem evaluateDecision_different_origin (policy : MatchPolicy) (token : String)
    (decision : Fetch.Decision (List Group)) (uri : Fetch.URI)
    (h : uri.origin ≠ decision.origin) : evaluateDecision policy token decision uri = none := by
  unfold evaluateDecision
  split
  · exact Fetch.different_origin _ _ _ h
  · rfl

/-- A strict retrieval failure denies even robots.txt; the rule-level exception cannot escape it. -/
theorem evaluateDecision_deny (policy : MatchPolicy) (token : String) (origin : Fetch.Origin)
    (h : validIdentifier (octets token) = true) :
    evaluateDecision policy token ⟨origin, .denyAll⟩ (Fetch.robotsURI origin) = some false := by
  simp only [evaluateDecision, h, ↓reduceIte]
  exact Fetch.deny_includes_robots _ _

end Robots
