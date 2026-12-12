/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

leanprover/lean-eval at commit 38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.GroupTheory.GolodShafarevich`, problem `golod_shafarevich_inequality` (manifest
`manifests/problems/golod_shafarevich_inequality.toml`, rev 1, submitter Kim Morrison, status
archived), distributed under the Apache License, Version 2.0 (the "License"). You may obtain a
copy of the License at https://www.apache.org/licenses/LICENSE-2.0. Unless required by applicable
law or agreed to in writing, software distributed under the License is distributed on an "AS IS"
BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License
for the specific language governing permissions and limitations under the License. lean-eval
ships no `NOTICE` file.

The adapted portions are `generatorRank`, `trivialZModpRep`, `relationRank` and the statement of
`golod_shafarevich_inequality`. ATLAS placed these declarations in the namespace below, recorded
the theorem as a wanted statement, and subsequently moved the declarations to this module and
supplied the proof. Mathematical statements are unchanged.
-/
module

public import Mathlib

/-!
# The Golod–Shafarevich inequality

`golod_shafarevich_inequality` is the Golod–Shafarevich inequality for finite `p`-groups: for a
nontrivial finite `p`-group `Q`,

```
d(Q) ^ 2 < 4 r(Q),
```

where `d(Q)` is the generator rank (minimal size of a generating set) and `r(Q)` is the relation
rank (`𝔽_p`-dimension of `H²(Q; 𝔽_p)`).

The two helper definitions `generatorRank` and `relationRank` below fix the meaning of `d(Q)`
and `r(Q)`. A finite `p`-group is viewed as a topological group with the discrete topology, so
that topological generation agrees with ordinary generation and continuous cohomology agrees with
ordinary group cohomology.

References: NSW (J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed.,
Grundlehren 323, Springer 2008), Theorem 3.9.7; J.-P. Serre, *Galois Cohomology*, Chapter I,
Appendix 2, Theorem 1.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GolodShafarevichWanted
namespace GroupTheory

open CategoryTheory

set_option linter.dupNamespace false in
/-- **Generator rank.** For a topological group $G$, the generator rank $d(G)$ is the least
natural number $k$ such that some finite subset of $G$ with $k$ elements generates a dense
subgroup of $G$, that is, a subgroup whose closure is all of $G$. If no finite subset of $G$
generates a dense subgroup, then $d(G)$ is defined to be $0$. For a finite discrete group this is
the ordinary minimal number of generators. -/
noncomputable def generatorRank
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : ℕ :=
  sInf {k : ℕ | ∃ S : Finset G, S.card = k ∧
    (Subgroup.closure (S : Set G)).topologicalClosure = ⊤}

set_option linter.dupNamespace false in
/-- **Trivial representation on $\mathbb{Z}/p\mathbb{Z}$.** For a natural number $p$ and a
topological group $G$, this is $\mathbb{Z}/p\mathbb{Z}$, with its discrete topology, regarded as
a continuous representation of $G$ over $\mathbb{Z}/p\mathbb{Z}$ on which every element of $G$
acts as the identity. -/
noncomputable def trivialZModpRep
    (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    TopRep (ZMod p) G :=
  TopRep.of (ContRepresentation.trivial (ZMod p) G (ZMod p))

set_option linter.dupNamespace false in
/-- **Relation rank.** For a prime $p$ and a topological group $G$, the relation rank $r(G)$
is the dimension over $\mathbb{F}_p = \mathbb{Z}/p\mathbb{Z}$ of the continuous cohomology
group $H^2(G, \mathbb{F}_p)$, where $G$ acts trivially on $\mathbb{F}_p$. If this space is
infinite-dimensional, then $r(G)$ is defined to be $0$. -/
noncomputable def relationRank
    (p : ℕ) [Fact p.Prime] (G : Type)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : ℕ :=
  Module.finrank (ZMod p)
    (continuousCohomology 2 (trivialZModpRep p G))

end GroupTheory

end MathlibExt.GroupTheory.GolodShafarevichWanted
