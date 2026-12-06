/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.RotatingCoordinator.Run

@[expose] public section

namespace Cslib.Distributed.RotatingCoordinator

/-- **Safety of rotating-coordinator consensus.** Every `ArticleRun` of Chandra and Toueg's
algorithm has uniform agreement, at-most-once decision and proposed-value validity, including
decisions by processes that later crash. The finite nonempty population is `Proc n = Fin (n + 1)`;
the correct-majority premise is equivalent to fewer than `⌈(n + 1) / 2⌉` crashes. The run uses
reliable channels and reliable broadcast, a permitted history of an eventually strong detector
(◇S), and proposals by every correct process. The existing safety abstraction permits polling
at enabled instructions. A decision is the first R-delivery after local invocation; earlier
upcalls are ignored and not replayed. These conventions cover the pre-invocation case left
unspecified by Figure 6 and do not impose a global ordering of proposals before deliveries.

Source: T. D. Chandra and S. Toueg, "Unreliable failure detectors for reliable distributed
systems", Journal of the ACM 43(2):225–267, 1996, §6.2, Figure 6, Lemma 6.2.1 and the safety
clauses of Theorem 6.2.3. -/
public theorem_wanted ArticleRun.uniformSafety_allTimes
    {n : ℕ} {V : Type*} [DecidableEq V] {ev : ℕ → Event n V}
    {F : FailureDetector.FailurePattern (Proc n)} {D : FailureDetector.Detector (Proc n)}
    {H : FailureDetector.History (Proc n)} (a : ArticleRun ev F D H) :
    (∀ (p q : Proc n) (i j : ℕ) (v w : V),
      Decides ev p i v → Decides ev q j w → v = w) ∧
    (∀ (p : Proc n) (i j : ℕ) (v w : V),
      Decides ev p i v → Decides ev p j w → i = j) ∧
    (∀ (p : Proc n) (t : ℕ) (v : V),
      Decides ev p t v → ∃ (q : Proc n) (i : ℕ), i < t ∧ ev i = .propose q v)

end Cslib.Distributed.RotatingCoordinator
