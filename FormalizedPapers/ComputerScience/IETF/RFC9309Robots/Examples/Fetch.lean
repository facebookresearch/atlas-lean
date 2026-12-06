/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9309Robots.Fetch

-- BEGIN FETCH TESTS
namespace Robots.Fetch.Tests

private def home : Origin := ⟨"https", some ⟨"example.com", some "8443", none⟩⟩
private def other : Origin := ⟨"https", some ⟨"other.example", none, none⟩⟩
private def saved : Cache Bool := ⟨⟨home, true⟩, 86401⟩
private def hops (n : Nat) : List (Event Bool) := List.replicate n (.redirect (robotsURI other))

theorem robots_uri_port : robotsURIText home = "https://example.com:8443/robots.txt" := by decide
/-- §2.3 prints the location as `scheme:[//authority]/robots.txt`: the authority is optional. -/
theorem robots_uri_without_authority : robotsURIText ⟨"scheme", none⟩ = "scheme:/robots.txt" := by decide
theorem publication_utf8_plaintext : (Publication.mk (robotsURI home) true "text/plain").Conforms home := by
  simp [Publication.Conforms]
theorem publication_non_utf8_rejected : ¬ (Publication.mk (robotsURI home) false "text/plain").Conforms home := by
  simp [Publication.Conforms]
theorem http_error_examples : httpFailure 404 = some .unavailable ∧ httpFailure 503 = some .unreachable := by decide
theorem http_error_boundaries : httpFailure 399 = none ∧ httpFailure 400 = some .unavailable ∧
    httpFailure 499 = some .unavailable ∧ httpFailure 500 = some .unreachable ∧
    httpFailure 599 = some .unreachable ∧ httpFailure 600 = none := by decide

-- Zero, fifth, and sixth-hop boundaries, including a cross-authority final download.
theorem zero_redirects : run exampleConfig (.pending (start home)) [.downloaded true] =
    .fetched ⟨home, true⟩ := by decide
theorem fifth_redirect : step exampleConfig ⟨home, robotsURI other, 4⟩ (.redirect (robotsURI other) : Event Bool) =
    .pending ⟨home, robotsURI other, 5⟩ := by decide
theorem five_redirects_then_download : run exampleConfig (.pending (start home)) (hops 5 ++ [.downloaded true]) =
    .fetched ⟨home, true⟩ := by decide
theorem sixth_redirect_unavailable : run exampleConfig (.pending (start home)) (hops 6 ++ [.downloaded true]) =
    .failed home .unavailable := by decide
theorem extended_redirect_budget : run { exampleConfig with redirectLimit := 6, atLeastFive := by decide }
    (.pending (start home)) (hops 6 ++ [.downloaded true]) = .fetched ⟨home, true⟩ := by decide
theorem different_uri_origin : evaluate (Decision.mk home (.rules true)) (robotsURI other) (fun p _ => p) =
    none := by decide
theorem different_uri_port : evaluate (Decision.mk home (.rules true))
    (robotsURI ⟨"https", some ⟨"example.com", some "9443", none⟩⟩) (fun p _ => p) =
    none := by decide
theorem different_uri_scheme : evaluate (Decision.mk home (.rules true))
    (robotsURI { home with scheme := "http" }) (fun p _ => p) = none := by decide
theorem download_produces_rules : decideOutcome exampleConfig 0 false .keepDenying none
    (.fetched ⟨home, true⟩) = some ⟨home, .rules true⟩ := by decide

-- Unavailable MAY is not MUST allow. Short unreachable denies despite a permissive cache.
theorem unavailable_may_allow : (strictFailure exampleConfig home .unavailable 0 true .keepDenying
    (some saved)).policy = .allowAll := by decide
theorem unavailable_may_deny : (strictFailure exampleConfig home .unavailable 0 false .keepDenying
    (some saved)).policy = .denyAll := by decide
theorem short_outage_despite_cache : (strictFailure exampleConfig home .unreachable (30 * 86400 - 1) true .useCached
    (some saved)).policy = .denyAll := by decide
theorem long_outage_use_cache : (strictFailure exampleConfig home .unreachable (30 * 86400) true .useCached
    (some saved)).policy = .rules true := by decide
theorem long_outage_assume_unavailable : (strictFailure exampleConfig home .unreachable (30 * 86400) true
    .assumeUnavailable (some saved)).policy = .allowAll := by decide
theorem long_outage_keep_denying : (strictFailure exampleConfig home .unreachable (30 * 86400) true .keepDenying
    (some saved)).policy = .denyAll := by decide
theorem custom_long_outage_threshold : (strictFailure { exampleConfig with
    longOutageSeconds := 7 * 86400
    positiveThreshold := by decide } home .unreachable (7 * 86400) true .assumeUnavailable
    (some saved)).policy = .allowAll := by decide
theorem cache_first_alternative : (cacheFirstAlternative exampleConfig home .unreachable 0 true .useCached
    (some saved)).policy = .rules true := by decide
theorem foreign_cache : cachedPolicy other (some saved) = .denyAll := by decide
theorem absent_cache : cachedPolicy home (none : Option (Cache Bool)) = .denyAll := by decide
theorem deny_robots_example : evaluate (Decision.mk home (.denyAll : Policy Bool)) (robotsURI home)
    (fun _ _ => true) = some false := by decide

-- Cache recommendation and byte-cap boundaries are independent of the access policy.
theorem cache_at_twenty_four_hours : (Cache.mk (Rules.mk home true) 86400).Recommended false := by
  simp [Cache.Recommended]
theorem cache_after_twenty_four_hours : ¬ saved.Recommended false := by simp [Cache.Recommended, saved]
theorem old_cache_unreachable : saved.Recommended true := Or.inr rfl
theorem cap_larger_than_input : parsingBytes exampleConfig 511999 = 511999 := by decide
theorem cap_equal_to_input : parsingBytes exampleConfig 512000 = 512000 := by decide
theorem cap_truncates_input : parsingBytes exampleConfig 512001 = 512000 := by decide
theorem uncapped_input : parsingBytes { exampleConfig with parsingCap := none } 512001 = 512001 := by decide
theorem invalid_cap : ¬ 512000 ≤ 511999 := by decide
theorem pending_has_no_decision : decideOutcome exampleConfig 0 true .useCached (some saved)
    (.pending (start home)) = none := by decide
theorem terminal_failure_stops : run exampleConfig (.pending (start home))
    [.failed .unreachable, .downloaded true] = .failed home .unreachable := by decide

end Robots.Fetch.Tests
