/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.SingularHomology.LocalCoefficients

open CategoryTheory Limits LocalCoefficientSystem.SingularChains
open MathlibExt.Topology.SingularHomologyWithLocalCoefficientsWanted
open scoped Simplicial

universe u

variable (X : TopCat.{u}) (A : AddCommGrpCat.{u})

-- A constant system gives the usual target-minus-source formula on a singular edge.
example (σ : (TopCat.toSSet.obj X) _⦋1⦌) (C : ChainComplex AddCommGrpCat.{u} ℕ)
    (ι : ∀ (m : ℕ) (_ : (TopCat.toSSet.obj X) _⦋m⦌), A ⟶ C.X m) :
    (∑ i : Fin 2, (-1 : ℤ) ^ i.val • faceComponent X (.constant A) C ι 0 σ i) =
      ι 0 ((TopCat.toSSet.obj X).δ 0 σ) - ι 0 ((TopCat.toSSet.obj X).δ 1 σ) := by
  simp [Fin.sum_univ_two, faceComponent, sub_eq_add_neg]

-- Read the constant-system conclusion through the public homology specification, for any degree.
example (n : ℕ) :
    Nonempty ((singularHomologyWithLocalCoefficients X (.constant A) n).val ≅
      (((AlgebraicTopology.singularChainComplexFunctor _).obj A).obj X).homology n) := by
  obtain ⟨C, _, _, _, hc, hH⟩ := (singularHomologyWithLocalCoefficients X (.constant A) n).property
  rw [hH]
  exact (hc A rfl).map ((HomologicalComplex.homologyFunctor _ _ n).mapIso)
