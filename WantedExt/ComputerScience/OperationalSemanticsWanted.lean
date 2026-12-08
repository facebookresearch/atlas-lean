/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.OperationalSemantics

/-!
# Behaviour of deterministic operational semantics

In a deterministic operational semantics, every configuration reduces to exactly one final
configuration, reaches a stuck configuration, or diverges. Determinism forgets labels;
divergence allows arbitrary labels.
-/

@[expose] public section

namespace Cslib.LTS

open Cslib.Languages.OperationalSemantics

/-- **Deterministic behaviour trichotomy.** In a deterministic operational semantics, every
configuration has exactly one of three behaviours: finite reduction (in zero or more steps) to
exactly one final configuration, finite reduction to a stuck configuration (a terminal
configuration that is not final), or divergence along an infinite transition sequence
(configurations may repeat). Determinism means that the underlying unlabelled transition relation
has at most one successor, regardless of labels. Final configurations have no outgoing
transitions. No finiteness, decidability, totality or nonempty-final-set assumption is required.

Source: G. D. Plotkin, *A structural approach to operational semantics*, Journal of Logic and
Algebraic Programming 60–61 (2004), 17–139, §1.2, Definitions 1–2, and §1.3, Note 3 and
Definition 6: https://homepages.inf.ed.ac.uk/gdp/publications/sos_jlap.pdf. The cited passages
give the transition-system definitions and determinism condition; they do not prove the
exhaustive, pairwise-exclusive trichotomy stated here. -/
theorem_wanted deterministic_behavior_trichotomy {Config Action : Type*}
    (S : OpSem Config Action) (hdet : S.Deterministic) (c : Config) :
    let evaluates := ∃! r, S.Steps c r ∧ S.Final r
    let stuck := ∃ r, S.Steps c r ∧ S.Stuck r
    let diverges := S.Diverges c
    (evaluates ∨ stuck ∨ diverges) ∧
      ¬ (evaluates ∧ stuck) ∧ ¬ (evaluates ∧ diverges) ∧ ¬ (stuck ∧ diverges)

end Cslib.LTS
