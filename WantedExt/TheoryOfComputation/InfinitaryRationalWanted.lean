/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.Transducers.InfinitaryRational
public import CSLibExt.Computability.Decidability.Basic

/-!
# Effective questions about infinitary rational relations

State and letter names in a finite description are natural numbers. The finite list of
transitions mentions only finitely many letters on either tape. This puts all finite
alphabets in *one* coding: a machine must be uniform in the entire input table, not chosen
separately for each alphabet size or transducer. Unused letters do not affect which pairs
are realized, or the subspace topology of the domain or image. The finite table has the
primitive coding given by its product of lists, so a decision problem below is a decision
problem on natural-number descriptions.

Source: O. Finkel, “Three applications to rational relations of the high undecidability of the
infinite Post correspondence problem in a regular ω-language”, *Int. J. Found. Comput. Sci.*
23 (2012), 1481–1497, §4.1 after Definition 4.1, and Theorems 4.3 and 4.4,
<https://arxiv.org/abs/1107.5886v1>. These are statements, not implementations of the
algorithms. The analytical-hierarchy results for other decision problems are distinct from
these questions; in particular continuity everywhere is not existence of a continuity point.
-/

public section

namespace Cslib.Automata.BuchiTransducer

/-- The domain and image of the accepted relation are regular ω-languages, effectively:
a single computable transformation constructs two finite Büchi automata for them. -/
public theorem_wanted computable_projections :
    ∃ project : BuchiTransducer ℕ ℕ → BuchiTable ℕ × BuchiTable ℕ, Computable project ∧
      ∀ t, (∀ x, ωAcceptor.Accepts (project t).1.toBuchi x ↔ x ∈ t.domain) ∧
        (∀ y, ωAcceptor.Accepts (project t).2.toBuchi y ↔ y ∈ t.image)

/-- Gire's functionality theorem: a machine decides from a finite table whether the transducer
is functional, that is, whether no input has two distinct outputs.

Source: F. Gire, "Two decidability problems for infinite words", *Information Processing
Letters* 22(3) (1986), 135–140; restated as Theorem 4.3 in Finkel (2012). -/
public theorem_wanted tm2Decidable_functional :
    Decidability.TM2Decidable (fun t : BuchiTransducer ℕ ℕ => t.Functional)

/-- Prieur's global continuity theorem: a machine decides from a finite table whether the
transducer is functional and its function is continuous on its domain.

Source: C. Prieur, "How to decide continuity of rational functions on infinite words",
*Theoretical Computer Science* 250(1–2) (2001), 71–82, erratum 276(1–2) (2002), 445–447;
restated as Theorem 4.4 in Finkel (2012). -/
public theorem_wanted tm2Decidable_functional_continuous :
    Decidability.TM2Decidable (fun t : BuchiTransducer ℕ ℕ =>
      ∃ h : t.Functional, Continuous (t.value h))

end Cslib.Automata.BuchiTransducer
