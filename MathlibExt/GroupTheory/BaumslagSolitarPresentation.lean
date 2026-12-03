/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup

/-!
# The Baumslag–Solitar relator

The two choices of generator labels in the existing ATLAS presentations use the same word. The
word uses natural exponents, including zero, so it also serves the existing `BS1 0` presentation.
The positive-parameter group is defined in `MathlibExt.GroupTheory.BaumslagSolitar`.

## References

* Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester
  2022, version of July 29, 2022, Example 1.2.22 (p. 27),
  https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. The relator word here
  also allows zero exponents for the legacy presentations.
-/

@[expose] public section

namespace MetaMathlibExt.BaumslagSolitar

/-- **The Baumslag–Solitar relator.** For labels `a, b : Fin 2` and natural exponents `m, n`, this
is the free-group word `b * a ^ m * b⁻¹ * (a ^ n)⁻¹`, where the labels denote the corresponding
free generators. The second label is the conjugating generator. A zero power is the identity;
the definition of the word itself does not require the labels to be distinct. -/
abbrev relator (m n : ℕ) (a b : Fin 2) : FreeGroup (Fin 2) :=
  FreeGroup.of b * FreeGroup.of a ^ m * (FreeGroup.of b)⁻¹ * (FreeGroup.of a ^ n)⁻¹

end MetaMathlibExt.BaumslagSolitar
