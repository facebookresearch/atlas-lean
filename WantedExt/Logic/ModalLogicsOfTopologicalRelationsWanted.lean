/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.RCC8

@[expose] public section

namespace MathlibExt.Logic.ModalLogicsOfTopologicalRelationsWanted

open Cslib.Modal.RCC8

universe u

/-- The RCC8 modal logic of a class of concrete region structures is the set of formulas
true at every region under every valuation on every structure in the class. Atoms are
indexed by `ℕ`, and `Formula ℕ` has one box for each of the eight relations in `Rel`.
`RegionStructure` carries its own ambient space, topology and family of nonempty regular
closed regions; `model` interprets the boxes using `Rel.Holds`.

The full topological logic is the instance `structures = topStructures`: all full
regular closed families on nonempty topological spaces. The source's nonemptiness
convention is explicit in `topStructures`. The Euclidean logics are the instances
`structures = {euclideanStructure n family}`, for every `n : ℕ` and each
`family : EuclideanFamily`; their dimension is `n + 1`, so every positive dimension
is covered. These families are all regular closed regions, all convex regions, and
products of non-singleton closed intervals, respectively. Closed interval factors may
be bounded, closed rays, or the whole line, as in `rectangularFamily`.

Source: C. Lutz and F. Wolter, "Modal logics of topological relations", Logical Methods
in Computer Science 2(2), Paper 5 (2006), §§2–4, doi:10.2168/LMCS-2(2:5)2006;
https://arxiv.org/abs/cs/0605064v2. -/
public def_wanted modalLogic (structures : Set RegionStructure.{u}) :
    {L : Set (Formula ℕ) //
      ∀ φ : Formula ℕ, φ ∈ L ↔
        ∀ S ∈ structures,
          letI := S.topology
          ∀ valuation : S.regions → ℕ → Prop, ∀ region : S.regions,
            Cslib.Logic.Modal.Satisfies (model S.regions valuation) region φ}

end MathlibExt.Logic.ModalLogicsOfTopologicalRelationsWanted
