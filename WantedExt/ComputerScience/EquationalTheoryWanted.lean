/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.AppliedPiCalculus.EquationalTheory

/-!
# Equational theories and convergent subterm theories
-/

namespace Cslib.AppliedPiCalculus

open Cslib.Semantics.Rewriting

/-- **Equational theories and convergent subterm theories.** Equality modulo `E` is the least
equivalence containing every finite-support variable-substitution instance of an equation and
preserved by all function symbols (`eqModulo_isLeast`); names remain rigid.

For a finite equation presentation with no names on either side, whose oriented contextual
rewriting terminates and is confluent, and whose right sides are proper subterms of their left
sides or nullary signature constants, two arbitrary terms are equal modulo `E` if and only if
their chosen reachable normal forms are equal. The normal forms are chosen classically.

The reused API additionally assumes finitely many function symbols across all arities. No
infinitude assumption on variables or names, or nonemptiness assumption on `E`, is needed.

Sources: V. Cortier and S. Kremer, *Formal Models and Techniques for Analyzing Security
Protocols: A Tutorial*, Foundations and Trends in Programming Languages 1(3) (2014), §4.1.1,
doi:10.1561/2500000001, <https://inria.hal.science/hal-01090874>; M. Abadi and V. Cortier,
*Deciding knowledge in security protocols under equational theories*, Theoretical Computer
Science 367(1–2) (2006), §4.1, Definition 1 and the following normal-form characterization,
<https://members.loria.fr/VCortier/files/Papers/AbadiCortierTCS06.pdf>. -/
theorem_wanted convergentSubtermTheory_eqModulo_iff_normalForm_eq
    {L : FirstOrder.Language} {X N : Type*} [Finite (Σ n, L.Functions n)]
    (E : Set (L.Term (X ⊕ N) × L.Term (X ⊕ N)))
    (h : IsConvergentSubtermTheory E) (U V : L.Term (X ⊕ N)) :
    EqModulo E U V ↔
      (Normalizer.ofTerminating h.terminating).run U =
        (Normalizer.ofTerminating h.terminating).run V

end Cslib.AppliedPiCalculus
