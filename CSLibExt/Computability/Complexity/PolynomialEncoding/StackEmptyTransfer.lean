/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.StackWords

/-! # Transfers into an empty work register -/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.StackWords

open Function StackProgram.Code.Partial

variable {K : Type} [DecidableEq K]

-- The copy preserves the caller's complete store except the previously empty destination.
theorem copy_empty_run (src dst tmp : K) (h₁ : src ≠ dst) (h₂ : src ≠ tmp) (h₃ : dst ≠ tmp)
    (S : Store K) (hd : S dst = []) (ht : S tmp = []) :
    Works (copy src dst tmp) (2 * (S src).length + 2) S
      (some ((), update S dst (S src))) := by
  simpa only [hd, List.append_nil] using copy_run src dst tmp h₁ h₂ h₃ S ht

-- Moving a reversed word gives its original forward representation at the destination.
theorem move_empty_run (src dst : K) (hne : src ≠ dst) (S : Store K) (w : List Bool)
    (hs : S src = w.reverse) (hd : S dst = []) :
    Works (move src dst) (w.length + 1) S (some ((), setTwo S src dst [] w)) := by
  simpa only [hs, hd, List.reverse_reverse, List.length_reverse, List.append_nil] using
    move_run src dst hne S

end Cslib.Complexity.PolynomialEncoding.StackWords
