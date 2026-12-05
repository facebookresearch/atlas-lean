/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import MathlibExt.GroupTheory.BaumslagSolitarPresentation

/-!
# Baumslag–Solitar groups

For positive integers `m` and `n`, `BaumslagSolitar m n` is the group on two generators `a, b`
with the single defining relation `b * a ^ m * b⁻¹ = a ^ n`.

## References

* Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester
  2022, version of July 29, 2022, Example 1.2.22 (p. 27),
  https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf.
-/

@[expose] public section

namespace MetaMathlibExt

/-- **Baumslag–Solitar group.** For positive integers `m, n`, `BaumslagSolitar m n` is the
quotient of the free group on `a = 0` and `b = 1` in `Fin 2` by the normal closure of the
single relator `b * a ^ m * b⁻¹ * (a ^ n)⁻¹`. Thus the relation is `b * a ^ m * b⁻¹ = a ^ n`,
with `m` on the conjugated side. See Löh, *Geometric Group Theory* (2022), Example 1.2.22. -/
def BaumslagSolitar (m n : ℕ+) : Type := PresentedGroup {BaumslagSolitar.relator m n 0 1}

namespace BaumslagSolitar

instance (m n : ℕ+) : Group (BaumslagSolitar m n) :=
  inferInstanceAs (Group (PresentedGroup {relator m n 0 1}))

end BaumslagSolitar

end MetaMathlibExt
