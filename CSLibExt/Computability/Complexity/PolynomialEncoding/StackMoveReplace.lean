/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-!
# Destructively replacing a stack word with another

Clear the old destination before moving the source to it. The result is reversed, just as
with `move`, and the bound charges both the discarded word and the transferred word.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function
open StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

/-- Discard the old destination and consume the source into it in reverse order. -/
noncomputable def moveReplace (src dst : K) : Program K Unit :=
  bind (clear dst) (fun _ => move src dst)

/-- The only changes are the cleared source and the replacement destination. -/
theorem moveReplace_run (src dst : K) (hne : src ≠ dst) (S : Store K) :
    Works (moveReplace src dst) ((S src).length + (S dst).length + 2) S
      (some ((), setTwo S src dst [] (S src).reverse)) := by
  let T := update S dst []
  have hClear := clear_run dst S
  have hMove := move_run src dst hne T
  have hs : T src = S src := update_of_ne hne _ _
  have hd : T dst = [] := update_self _ _ _
  have he : setTwo T src dst [] (S src).reverse = setTwo S src dst [] (S src).reverse := by
    simp only [T, setTwo]
    rw [update_comm hne.symm, update_idem]
  rw [hs, hd, List.append_nil, he] at hMove
  exact (bind_some (q := fun _ => move src dst) hClear hMove).mono (by omega)

end Cslib.Complexity.PolynomialEncoding.StackWords
