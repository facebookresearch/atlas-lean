/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Log-space reductions compose, and L is closed under them

Source:
S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007 web draft,
§4.4, Lemma 4.15(a,b), pp. 84–85.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.LogSpaceReduction

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-!
# Log-space reductions compose, and L is closed under them

Both statements use the shared multi-tape definitions `LogSpaceRed`, `LogSpaceComputable` and
`LogSpace`. The register-model analogue proved in `CSLibExt/Complexity/ImplicitReader.lean`
(`Cslib.Complexity.ImplicitReader.compose_implicit`) is not connected to these classes.
-/

/-- **Log-space reductions are transitive.** For decision problems $A$, $B$ and $C$ on
bitstrings, if $A$ is log-space many-one reducible to $B$ and $B$ is log-space many-one
reducible to $C$, then $A$ is log-space many-one reducible to $C$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, §4.4, Lemma 4.15(a), pp. 84–85. -/
public theorem_wanted logSpaceRed_trans {A B C : DecisionProblem}
    (hAB : LogSpaceRed A B) (hBC : LogSpaceRed B C) : LogSpaceRed A C

/-- **L is closed under log-space reductions.** For decision problems $A$ and $B$ on
bitstrings, if $A$ is log-space many-one reducible to $B$ and $B$ belongs to the class
$\mathsf{L}$ (`LogSpace`), then $A$ belongs to $\mathsf{L}$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, §4.4, Lemma 4.15(b), pp. 84–85. -/
public theorem_wanted mem_logSpace_of_logSpaceRed {A B : DecisionProblem}
    (hAB : LogSpaceRed A B) (hB : B ∈ LogSpace) : A ∈ LogSpace

end MetaMathlibExt.Complexity.KeyTheorems.LogSpaceReduction
