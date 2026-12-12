/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/CycleCliqueRamsey.lean` (openai/math,
https://github.com/openai/math), revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source file and the applicable license files name no copyright holder or authors.
Authors: OpenAI (project attribution in lean/formalization.yaml).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import MathlibExt.Combinatorics.SimpleGraph.Ramsey

/-! # The cycle–clique Ramsey formula -/

namespace SimpleGraph

/-- For $m \ge n \ge 3$ other than $(3,3)$, the Erdős–Faudree–Rousseau–Schelp conjecture
predicts that the Ramsey number of the cycle on exactly $m$ vertices versus the clique on
$n$ vertices is $(m-1)(n-1)+1$. The first copy lies in the graph and the second in its
complement; neither copy has to be induced.

The exceptional value is already proved as `SimpleGraph.graphRamsey_three_three`:
`cycleGraph 3 = ⊤`, so the pair is two complete graphs on three vertices.

Conjecture: Erdős, Faudree, Rousseau, Schelp, *On cycle-complete graph Ramsey numbers*,
J. Graph Theory 2 (1978), no. 1, 53–64. A claimed proof for this range is OpenAI,
[*Cycle–clique Ramsey numbers*][paper], Theorem 1.1, p. 2 (September 25, 2026). The general
clause of the [pinned Lean comparator][comparator] informed the statement; this version
uses the existing `graphPairRamsey` on natural parameters.

[paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Cycle-clique-Ramsey-numbers-September-25-2026/Cycle-clique-Ramsey-numbers-September-25-2026.pdf
[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CycleCliqueRamsey.lean#L23-L27 -/
public theorem_wanted graphPairRamsey_cycle_complete {m n : ℕ} (hn : 3 ≤ n) (hnm : n ≤ m)
    (hex : (m, n) ≠ (3, 3)) :
    graphPairRamsey (cycleGraph m) (completeGraph (Fin n)) = (m - 1) * (n - 1) + 1

end SimpleGraph
