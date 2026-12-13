/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.DiscreteMarkSplitting
import Mathlib.Tactic

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology MarkedHomology
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev R (n : ℕ) := relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} Z n
private abbrev P {X : Type} [TopologicalSpace X] (A : Set X) :=
  TopPair.ofSubset (X := TopCat.of X) A

-- No connector to a different mark belongs to the image of ordinary first homology.
example {X : Type} [TopologicalSpace X] (A : Set X) [TotallyDisconnectedSpace A]
    (b : A) (paths : ∀ a : {a : A // a ≠ b}, Path b.val a.val.val) (a : {a : A // a ≠ b}) :
    connector (paths a) ∉ Set.range
      (singularHomologyPairQuotientMap AddCommGrpCat Z (P A) 1) := by
  obtain ⟨e, hi, hj⟩ := marked_split A b paths
  rintro ⟨x, hx⟩
  have eq := e.injective ((hi x).trans (hx.trans (hj a).symm))
  have h := congrArg (fun z ↦ z.2 a) eq
  simp at h

end
