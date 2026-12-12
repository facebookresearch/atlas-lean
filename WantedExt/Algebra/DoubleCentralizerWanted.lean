/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The double centralizer on a faithful semisimple module

The bicommutant of a finite-dimensional algebra in the endomorphisms of a faithful semisimple
module is the algebra itself (Milne, *Group Theory*, Theorem 7.22).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Center
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace MathlibExt.Algebra.DoubleCentralizerWanted

/--
**The double centralizer on a faithful semisimple module.** Let `A` be a finite-dimensional unital
algebra over a field `F`, and let `V` be a left `A`-module of finite dimension over `F` that is
faithful (only `0 ∈ A` acts on `V` as zero) and semisimple (a direct sum of simple left
`A`-modules, as `IsSemisimpleModule`). The `F`-vector-space structure on `V` is compatible with
the `A`-action (`IsScalarTower F A V`), as in Milne's conventions. Regard `A` as its image in
`E = Module.End F V` via `Module.toModuleEnd`. If the centralizer of a set of endomorphisms
consists of those commuting with every member of the set (`Set.centralizer`), then the
centralizer of the centralizer of `A` is `A` itself.

Source: J. S. Milne, *Group Theory*, version 4.01, Chapter 7, conventions on p. 101 and
Theorem 7.22 and Lemma 7.23, p. 110; centralizer convention on p. 109
(https://www.jmilne.org/math/CourseNotes/GT.pdf).
-/
public theorem_wanted double_centralizer
    (F : Type*) [Field F]
    (A : Type*) [Ring A] [Algebra F A] [FiniteDimensional F A]
    (V : Type*) [AddCommGroup V] [Module F V] [Module A V] [IsScalarTower F A V]
    [FiniteDimensional F V] [IsSemisimpleModule A V]
    (hfaith : ∀ a : A, (∀ v : V, a • v = 0) → a = 0) :
    Set.centralizer (Set.centralizer (Set.range ⇑(Module.toModuleEnd F (S := A) V))) =
      Set.range ⇑(Module.toModuleEnd F (S := A) V)

end MathlibExt.Algebra.DoubleCentralizerWanted
