/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.Asymmetric

/-!
# Tests for asymmetric communication

An output leaf sends no bits and is a `[0, 0]`-protocol, one bit from Alice is counted against
her budget, the empty rectangle is a `1`-rectangle, and the constant-`true` function makes every
rectangle a `1`-rectangle.
-/

namespace MathlibExt.Computability.CommunicationComplexity

/-- An output leaf sends no bits. -/
example {X Y : Type*} (v : Bool) (x : X) (y : Y) : (Protocol.output v).bitsSent x y = (0, 0) :=
  rfl

/-- An output leaf is a `[0, 0]`-protocol. -/
example {X Y : Type*} (v : Bool) : (Protocol.output v : Protocol X Y).IsABProtocol 0 0 :=
  fun _ _ => ⟨le_rfl, le_rfl⟩

/-- One question by Alice costs her one bit and Bob none. -/
example {X Y : Type*} (g : X → Bool) (x : X) (y : Y) :
    (Protocol.alice g (.output false) (.output true) : Protocol X Y).bitsSent x y = (1, 0) := by
  simp only [Protocol.bitsSent]
  split_ifs <;> rfl

/-- The empty rectangle is a `1`-rectangle of every function. -/
example {X Y : Type*} (f : X → Y → Bool) (B : Set Y) : IsOneRectangle f ∅ B := by
  simp [IsOneRectangle]

/-- For the constant-`true` function every rectangle is a `1`-rectangle. -/
example {X Y : Type*} (A : Set X) (B : Set Y) : IsOneRectangle (fun _ _ => true) A B :=
  fun _ _ => rfl

end MathlibExt.Computability.CommunicationComplexity
