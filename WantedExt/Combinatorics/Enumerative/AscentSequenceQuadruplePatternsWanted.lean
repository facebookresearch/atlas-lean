/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceBinomialFibonacci
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadrupleCardFormulas
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatterns
public import MathlibExt.Combinatorics.Enumerative.MotzkinNumber
public import MathlibExt.Combinatorics.Enumerative.WeakAscentClass86
public import MathlibExt.Combinatorics.Enumerative.WeakAscentWilfClass162
public import MathlibExt.Combinatorics.Enumerative.WeakAscentWilfClass205
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass61
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsReduciblePatternSets
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass219
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass99
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass206
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass93
public import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentClass211

namespace MetaMathlibExt

@[expose] public section

/-- **Number of Wilf classes of ascent sequences avoiding four length-3 patterns.** For a set $P$
of patterns, let $A_n(P)$ be the set of ascent sequences of length $n$ avoiding every pattern in
$P$. As $P$ ranges over the $4$-element subsets of the thirteen patterns of length three, the
counting sequences $n \mapsto |A_n(P)|$ take exactly $74$ distinct values. Equivalently, there are
$74$ A-Wilf-equivalence classes of such quadruples, where $P$ and $Q$ are A-Wilf equivalent when
$|A_n(P)| = |A_n(Q)|$ for every $n \ge 0$.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 1 (`integers-2025-A80-thm-1`). -/
public theorem_wanted ascent_wilf_classes_quadruples :
    ((fun P : Finset (List ℕ) => fun n : ℕ => (ascentAvoiders P n).ncard) ''
        ↑(lengthThreePatterns.powersetCard 4)).ncard = 74

/-- **WA-Wilf classes of pattern quadruples.** Write $\mathrm{WA}_n(P)$ for the set of weak ascent
sequences of length $n$ avoiding every pattern in $P$, and call two sets of patterns $P$ and $Q$
WA-Wilf equivalent when $|\mathrm{WA}_n(P)| = |\mathrm{WA}_n(Q)|$ for every $n \ge 0$. As $P$
ranges over the $4$-element subsets of the thirteen patterns of length three, the counting
sequences $n \mapsto |\mathrm{WA}_n(P)|$ take exactly $228$ or exactly $229$ distinct values;
that is, there are $228$ or $229$ WA-Wilf equivalence classes of such quadruples.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 2 (`integers-2025-A80-thm-2`). -/
public theorem_wanted weakAscent_wilf_classes_quadruples :
    ((fun P : Finset (List ℕ) => fun n : ℕ => (weakAscentAvoiders P n).ncard) ''
        ↑(lengthThreePatterns.powersetCard 4)).ncard = 228 ∨
      ((fun P : Finset (List ℕ) => fun n : ℕ => (weakAscentAvoiders P n).ncard) ''
        ↑(lengthThreePatterns.powersetCard 4)).ncard = 229

end

end MetaMathlibExt
