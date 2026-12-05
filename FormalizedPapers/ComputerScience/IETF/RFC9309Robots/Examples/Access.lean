/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Access

/-! End-to-end boundary checks of the retrieval/parser/matcher composition. -/

set_option autoImplicit false

namespace RobotsTest

open Robots

private def home : Fetch.Origin := ⟨"https", some ⟨"example.com", some "8443", none⟩⟩
private def away : Fetch.Origin := ⟨"https", some ⟨"other.example", none, none⟩⟩
private def body : List UInt8 := octets "User-agent: ExampleBot\nDisallow: /private\n"

/-- Figure 1's ExampleBot is included in the identification string. Purpose adequacy is external. -/
theorem identification_example :
    identificationRecommended "ExampleBot"
      "Mozilla/5.0 (compatible; ExampleBot/0.1; https://www.example.com/bot.html)" := by
  unfold identificationRecommended
  decide +kernel

/-- A valid token alone does not meet the substring recommendation. -/
theorem identification_missing_token :
    ¬ identificationRecommended "ExampleBot" "OtherBot/1.0" := by
  unfold identificationRecommended
  decide +kernel

/-- Cap-free retrieval passes the whole body through the line-recovering parser. -/
theorem uncapped_download :
    parseDownload publishedSyntax { Fetch.exampleConfig with parsingCap := none } body =
      parseBytes publishedSyntax body := rfl

/-- A cross-authority download is evaluated for the initial origin and blocks a matching path. -/
theorem redirect_download_then_match :
    let events : List (Fetch.Event (List UInt8)) :=
      [.redirect (Fetch.robotsURI away), .downloaded body]
    let outcome := Fetch.run Fetch.exampleConfig (.pending (Fetch.start home))
      (events.map (parseEvent publishedSyntax Fetch.exampleConfig))
    let decision := Fetch.decideOutcome Fetch.exampleConfig 0 true .keepDenying none outcome
    decision.bind (fun d => evaluateDecision recommendedMatching "ExampleBot" d
      ⟨home, "/private/file", none⟩) = some false := by
  decide +kernel

/-- Rules obtained across a redirect must not be reused for the redirect target's origin. -/
theorem redirect_download_scope :
    let events : List (Fetch.Event (List UInt8)) :=
      [.redirect (Fetch.robotsURI away), .downloaded body]
    let outcome := Fetch.run Fetch.exampleConfig (.pending (Fetch.start home))
      (events.map (parseEvent publishedSyntax Fetch.exampleConfig))
    let decision := Fetch.decideOutcome Fetch.exampleConfig 0 true .keepDenying none outcome
    decision.bind (fun d => evaluateDecision recommendedMatching "ExampleBot" d
      ⟨away, "/private/file", none⟩) = none := by
  decide +kernel

/-- A network failure's complete-disallow survives the rule-level robots.txt exception. -/
theorem network_failure_blocks_robots :
    let outcome := Fetch.run Fetch.exampleConfig (.pending (Fetch.start home))
      ([Fetch.Event.failed .unreachable].map (parseEvent publishedSyntax Fetch.exampleConfig))
    let decision := Fetch.decideOutcome Fetch.exampleConfig 0 true .keepDenying none outcome
    decision.bind (fun d => evaluateDecision recommendedMatching "ExampleBot" d
      (Fetch.robotsURI home)) = some false := by
  decide +kernel

/-- A parsed ruleset, unlike complete-disallow, preserves the implicit robots.txt allow. -/
theorem fetched_rules_allow_robots :
    evaluateDecision recommendedMatching "ExampleBot"
      ⟨home, .rules (parse publishedSyntax "User-agent: *\nDisallow: /\n")⟩
      (Fetch.robotsURI home) = some true := by
  decide +kernel

/-- Query delimiters are included once, outside the supplied query data. -/
theorem path_with_query :
    pathAndQuery ⟨home, "/a", some "x=1"⟩ = octets "/a?x=1" := by
  decide +kernel

/-- An explicitly empty query is not confused with an absent query. -/
theorem path_with_empty_query :
    pathAndQuery ⟨home, "/a", some ""⟩ = octets "/a?" := by
  decide +kernel

/-- The integrated API rejects invalid crawler tokens even under an allow-all decision. -/
theorem decision_invalid_token :
    evaluateDecision recommendedMatching "Bot2" ⟨home, .allowAll⟩ (Fetch.robotsURI home) = none := by
  decide +kernel

end RobotsTest
