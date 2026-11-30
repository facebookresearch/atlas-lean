/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import OpenConjectures.Combinatorics.OddLatinSquareTransversal.Statement
import OpenConjectures.Computability.BeaverMathOlympiadProblem1.Statement
import OpenConjectures.Computability.BeaverMathOlympiadProblem2.Statement
import OpenConjectures.Computability.BeaverMathOlympiadProblem5.Statement
import OpenConjectures.NumberTheory.ScholzBrauerConjecture.Statement
import OpenConjectures.Topology.CardinalityLindelof.Statement
import OpenConjectures.Topology.HomogenousProblem13.Statement
import OpenConjectures.Topology.HomogenousProblem14.Statement
import OpenConjectures.Topology.HomogenousProblem15.Statement
import OpenConjectures.Topology.HomogenousProblem16.Statement
import OpenConjectures.Topology.HomogenousProblem17.Statement
import Mathlib.Tactic.NormNum

/-! Client checks for traced statement interfaces and their concrete helper definitions. -/

open OpenConjectures.Combinatorics OpenConjectures.Computability
open OpenConjectures.NumberTheory OpenConjectures.Topology

#check (BeaverMathOlympiadProblem1.beaverProblem1 : Prop)
#check (BeaverMathOlympiadProblem2.beaverProblem2Antihydra : Prop)
#check (BeaverMathOlympiadProblem2.beaverProblem2Set : Prop)
#check (BeaverMathOlympiadProblem5.beaverProblem5 : Prop)
#check (CardinalityLindelof.lindelofCard : Prop)
#check (HomogenousProblem13.problem13 : Prop)
#check (HomogenousProblem14.problem14 : Prop)
#check (HomogenousProblem15.problem15 : Prop)
#check (HomogenousProblem16.problem16 : Prop)
#check (HomogenousProblem17.problem17 : Prop)
#check (ScholzBrauerConjecture.conjecture : Prop)
#check (OddLatinSquareTransversal.conjecture : Prop)

example : ScholzBrauerConjecture.IsAdditionChain [1, 2, 3] := by
  norm_num [ScholzBrauerConjecture.IsAdditionChain]
example : ¬ ScholzBrauerConjecture.IsAdditionChain [] := by
  simp [ScholzBrauerConjecture.IsAdditionChain]
example : ¬ ScholzBrauerConjecture.IsAdditionChain [1, 3] := by
  norm_num [ScholzBrauerConjecture.IsAdditionChain]

private def singletonLatin : OddLatinSquareTransversal.LatinSquare 1 where
  mat _ _ := 0
  row_injective _ := fun _ _ _ => Subsingleton.elim _ _
  col_injective _ := fun _ _ _ => Subsingleton.elim _ _

example : OddLatinSquareTransversal.IsTransversal singletonLatin id :=
  ⟨Function.injective_id, fun _ _ _ => Subsingleton.elim _ _⟩
example (L : OddLatinSquareTransversal.LatinSquare 2) :
    ¬ OddLatinSquareTransversal.IsTransversal L (fun _ => 0) := by
  rintro ⟨h, _⟩
  have h01 : (0 : Fin 2) = 1 := h rfl
  exact (by decide : (0 : Fin 2) ≠ 1) h01

-- The upstream and copied column-injectivity spellings reduce to the same function.
example {n : ℕ} (M : Matrix (Fin n) (Fin n) (Fin n)) (j : Fin n) :
    (fun i => M i j) = M.transpose j := rfl

example (X : Type*) [TopologicalSpace X] :
    CardinalityLindelof.HasGDeltaSingletons X ↔ ∀ x : X, IsGδ ({x} : Set X) := Iff.rfl
example (X : Type*) [TopologicalSpace X] [Subsingleton X] : HomogeneousSpace X :=
  ⟨fun x y => ⟨Homeomorph.refl X, Subsingleton.elim _ _⟩⟩
example (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    HasCountableNetwork X := hasCountableNetwork_of_secondCountable X

#check_failure (show BeaverMathOlympiadProblem1.beaverProblem1 from
  BeaverMathOlympiadProblem1.beaverProblem1)
#check_failure (show ScholzBrauerConjecture.conjecture from ScholzBrauerConjecture.conjecture)
#check_failure (show OddLatinSquareTransversal.conjecture from OddLatinSquareTransversal.conjecture)
