/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.FlutedFragment

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula

universe u v

variable {L : Language.{u, v}}

-- A nullary relation is a sentence without any variable slots.
example (r : L.Relations 0) : IsFluted false 0 (flutedAtom (n := 0) r (by decide)) :=
  .relation r (by decide) (by decide)

-- In a three-slot context the binary atom uses slots 1 and 2, not slots 0 and 1.
example (r : L.Relations 2) :
    flutedAtom (n := 3) r (by decide) =
      .rel r (fun i => .var (.inr (Fin.natAdd 1 i))) := rfl

-- Two quantifiers close the binary atom, with a width of two rather than zero.
example (r : L.Relations 2) :
    IsFluted false 2 ((flutedAtom (n := 2) r (by decide)).all.all) :=
  .all (.all (.relation r (by decide) (by decide)))

-- The equality extension includes equality of the final two slots.
example : IsFluted true 2
    (.equal (.var (.inr (0 : Fin 2))) (.var (.inr (1 : Fin 2))) : L.BoundedFormula Empty 2) :=
  .equality (by decide) (by decide)
