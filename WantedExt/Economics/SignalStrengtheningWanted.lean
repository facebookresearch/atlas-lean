/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.SignalStrengthening

/-!
# Wanted: the strengthening calculus for signal comparisons

A signal on a nonempty finite state space `Ω` is a finite partition of
`Ω × [0, 1]` into nonempty realizations, in the per-state-section sense: each
section `{x | (ω, x) ∈ s}` is null-measurable for Lebesgue measure. The join
`π ∨ π'` of two signals is the signal whose realizations are the nonempty
intersections of a realization of `π` with a realization of `π'`; the trivial
signal `π̲` has the single realization `Ω × [0, 1]`. The strengthening `P̄` of a
relation `P` on signals holds of `(π, π')` when `P` holds of `(π ∨ π̂, π' ∨ π̂)`
for every signal `π̂`.

The definitions are in `Domains.Economics.SignalStrengthening`. The wanted theorem states
the basic calculus of the strengthening operator:
`P̄ ⊆ P`, idempotence, monotonicity in `P`, and the sandwich lemma.

## References

* B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals*,
  American Economic Review 114(9) (2024), 2981–3006,
  https://doi.org/10.1257/aer.20230430: Section I (signals, realizations,
  the join), Section IV (strengthening and its properties (i)–(iii)) and
  Lemma 1.
-/

@[expose] public section

open scoped Set

namespace MathlibExt.Economics.SignalStrengtheningWanted

open Domains.Economics.SignalStrengthening

/-- **Strengthening of signal comparisons** (Brooks–Frankel–Kamenica,
*Comparisons of signals*, Section IV, properties (i)–(iii), and Lemma 1). For
relations on signals: the strengthening is contained in the original relation,
strengthening is idempotent, inclusion of relations is preserved under
strengthening, and a relation sandwiched between a strengthening and its
original relation has the same strengthening. -/
theorem_wanted signalStrengthening_properties (Ω : Type*) [Fintype Ω]
    [Nonempty Ω] (P P' Q : Signal Ω → Signal Ω → Prop) :
    (∀ π π', strengthening Ω P π π' → P π π') ∧
      (strengthening Ω (strengthening Ω P) = strengthening Ω P) ∧
      ((∀ π π', P π π' → P' π π') →
        ∀ π π', strengthening Ω P π π' → strengthening Ω P' π π') ∧
      (((∀ π π', strengthening Ω Q π π' → P π π') ∧
        (∀ π π', P π π' → Q π π')) →
        strengthening Ω P = strengthening Ω Q)

end MathlibExt.Economics.SignalStrengtheningWanted
