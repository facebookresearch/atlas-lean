/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareCharactersOnTwoUnitsAtDiscriminant229

open Polynomial MetaMathlibExt

example : let f : ℤ[X] := X^3-4*X-1; let O := AdjoinRoot f
    ∃ u v : Oˣ, u.val=AdjoinRoot.root f ∧ v.val=AdjoinRoot.root f+2 ∧ ¬IsSquare (u*v).val := by
  obtain ⟨u,v,_,_,U,V,_,_,h⟩ :=
    two_residue_characters_detect_every_exponent_parity_in_the_cubic_order_of_discriminant_229
  exact ⟨u,v,U,V,by simpa using (h 1 1 false).2.2⟩
