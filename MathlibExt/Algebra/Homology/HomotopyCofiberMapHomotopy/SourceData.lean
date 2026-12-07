/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCofiber

/-!
# Related two-step source data for cofiber-map homotopies

The source component of a homotopy between cofiber maps runs backwards
through two related steps of the original shape. The native composed
shape records those two steps. Its boundary has a positive incoming
target-differential term and a negative outgoing source-differential
term, matching the signed differential of the native cofiber.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace HomologicalComplex.homotopyCofiber.MapHomotopy

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  (F K : HomologicalComplex C c)

/-- Components running backwards through two native related steps. -/
abbrev SecondSourceData := ∀ i j, (c.trans c).Rel j i → (F.X i ⟶ K.X j)

variable {F K} (γ : SecondSourceData F K)

/-- The incoming target-differential contribution of the second source data. -/
def incoming (i j : ι) (hji : c.Rel j i) : F.X i ⟶ K.X j :=
  if hj : c.Rel (c.prev j) j then
    γ i (c.prev j) ⟨j, hj, hji⟩ ≫ K.d (c.prev j) j
  else 0

/-- The outgoing source-differential contribution of the second source data. -/
def outgoing (i j : ι) (hji : c.Rel j i) : F.X i ⟶ K.X j :=
  if hi : c.Rel i (c.next i) then
    F.d i (c.next i) ≫ γ (c.next i) j ⟨i, hji, hi⟩
  else 0

/-- The signed boundary of the two-step source data on a related edge. -/
def boundary (i j : ι) (hji : c.Rel j i) : F.X i ⟶ K.X j :=
  incoming γ i j hji - outgoing γ i j hji

end HomologicalComplex.homotopyCofiber.MapHomotopy
