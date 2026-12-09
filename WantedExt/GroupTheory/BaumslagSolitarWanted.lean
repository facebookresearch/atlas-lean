/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Data.PNat.Basic
public import MathlibExt.GroupTheory.BaumslagSolitarPresentation

@[expose] public section

namespace MathlibExt.GroupTheory.BaumslagSolitarWanted

/-- Construct the Baumslag–Solitar group for positive integers `m` and `n` as the
one-relator quotient `⟨a, b | b * a ^ m * b⁻¹ = a ^ n⟩`. The bundled group must equal
the quotient of `FreeGroup (Fin 2)` by the normal closure of the singleton relator
`b * a ^ m * b⁻¹ * (a ^ n)⁻¹`, with `a = 0` and `b = 1`.
Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, summer semester 2022,
version of July 29, 2022, Example 1.2.22,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public def_wanted baumslagSolitar (m n : ℕ+) :
    {G : GrpCat.{0} //
      G = GrpCat.of
        (PresentedGroup {MetaMathlibExt.BaumslagSolitar.relator m n 0 1})}

end MathlibExt.GroupTheory.BaumslagSolitarWanted
