/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Improved bounds for the sunflower lemma

Copyright (c) 2026 Justus Springer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justus Springer

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Combinatorics.ImprovedBoundsSunflowerLemma`
(problem `annals_improved_bounds_sunflower_lemma`, manifest
`manifests/problems/annals_improved_bounds_sunflower_lemma.toml`, rev 1, submitter Justus Springer,
status active), distributed under the Apache License, Version 2.0. lean-eval ships no `NOTICE` file.
Changes made: retained the benchmark's set-family definitions, replaced `EvalTools.Markers` with
`Batteries.Util.ProofWanted`, and placed the declarations in the namespace
`MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemmaWanted`. The benchmark uses a separate
unspecified `C`; here the wanted proposition binds that coefficient existentially and imports the
unchanged threshold formula from `MathlibExt.Combinatorics.SetFamily.ImprovedSunflowerBound`.
Mathematical source: R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the
sunflower lemma*, Annals of Mathematics 194 (3), 2021, Theorem 1.4. The benchmark credits
https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
`AnnalsChallenge/AnnalsOfMathematics/2021-194-3-ImprovedBoundsSunflowerLemma.lean`.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SetFamily.ImprovedSunflowerBound

@[expose] public section

namespace MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemmaWanted
/-!
# Main Statement from Improved bounds for the sunflower lemma

The wanted statement is Theorem 1.4 of Alweiss, Lovett, Wu and Zhang: one unspecified
absolute coefficient works for every admissible family. The numerical comparison in the
imported module uses a particular coefficient; its conclusion is an inequality of thresholds.
-/

set_option autoImplicit false

namespace Set

variable {X : Type*}

/-- **Sunflower.** Let $r \in \mathbb{N}$ and let $S$ be a family of subsets of a type $X$. Then
$S$ is an $r$-sunflower if $S$ has exactly $r$ members (its cardinality is taken to be $0$ when
$S$ is infinite) and any two distinct members $A \ne B$ of $S$ satisfy $A \cap B = \bigcap S$,
the intersection of all members of $S$.

Source: R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*,
Annals of Math 194 (3), 2021, Definition 1.1. -/
def IsSunflower (r : ℕ) (S : Set (Set X)) : Prop :=
  S.ncard = r ∧ S.Pairwise (fun A B ↦ A ∩ B = ⋂₀ S)

/-- **Bounded-size set systems.** Let $w \in \mathbb{N}$ and let $\mathcal{F}$ be a family of
subsets of a type $X$. Then $\mathcal{F}$ is a $w$-set system if every member $A \in \mathcal{F}$
has at most $w$ elements, where the size of an infinite set is taken to be $0$.

Source: R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*,
Annals of Math 194 (3), 2021, second sentence of the introduction. -/
def IsSystem (w : ℕ) (ℱ : Set (Set X)) : Prop := ∀ A ∈ ℱ, A.ncard ≤ w

end Set

namespace ImprovedBoundsSunflowerLemma

open MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemma (lowerBound)

universe u

/--
**Alweiss–Lovett–Wu–Zhang sunflower bound.** There is an absolute real constant $c$ with the
following property. For all natural numbers
$r\ge3$ and $w\ge2$, let $X$ be a finite ground set and $\mathcal F$ a family of distinct
subsets of $X$, each of size at most $w$. If

$$|\mathcal F| \ge \bigl(c r^3 \log_{1.9} w\,\log_{1.9}(\log_{1.9} w)\bigr)^w,$$

then there is a subfamily $S\subseteq\mathcal F$ of exactly $r$ members such that any two
distinct members of $S$ intersect in $\bigcap S$. Here $\log_b x=\ln(x)/\ln(b)$ on positive
arguments; the base $1.9$ makes the iterated logarithm positive even at $w=2$.

Source: R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*,
[arXiv:1908.08483v3](https://arxiv.org/abs/1908.08483v3), p. 2, Theorem 1.4 and the paragraph
after it. The coefficient is not specified there. Adapted from the AnnalsChallenge statement
via lean-eval, problem `annals_improved_bounds_sunflower_lemma`, with its unspecified
coefficient bound inside the proposition rather than named separately.
-/
public theorem_wanted theorem_1_4 :
    ∃ c : ℝ, ∀ (r w : ℕ), 3 ≤ r → 2 ≤ w → ∀ (X : Type u) [Finite X] (ℱ : Set (Set X)),
      Set.IsSystem w ℱ → lowerBound r c w ≤ ℱ.ncard → ∃ S ⊆ ℱ, Set.IsSunflower r S

end ImprovedBoundsSunflowerLemma

end MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemmaWanted
