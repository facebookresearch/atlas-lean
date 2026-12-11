/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace MathlibExt.Algebra.SimpleSubmoduleComplementWanted

/-- **Choosing a complement from a specified family of simple submodules.** Let `A` be a
finite-dimensional unital algebra over a field `F`, and let `V` be a finite-dimensional
`F`-vector space with a left `A`-module structure compatible with its `F`-action. If a given
indexed family `S` of simple `A`-submodules has supremum `⊤`, then every `A`-submodule `W`
has a complement that is the supremum of an independent subfamily of `S`. The original
family need not be independent. Compatibility of the scalar actions is expressed by
`IsScalarTower F A V`.

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf),
version 4.01, Chapter 7, conventions on p. 101 and Proposition 7.12, pp. 106–107. -/
public theorem_wanted exists_iSupIndep_isCompl
    (F A V : Type*) [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup V] [Module F V] [Module A V] [IsScalarTower F A V]
    [FiniteDimensional F V] (I : Type*) (S : I → Submodule A V)
    (h_simple : ∀ i, IsSimpleModule A (S i)) (h_sum : (⨆ i, S i) = ⊤)
    (W : Submodule A V) :
    ∃ J : Set I, iSupIndep (fun j : J => S j) ∧ IsCompl W (⨆ j : J, S j)

end MathlibExt.Algebra.SimpleSubmoduleComplementWanted
