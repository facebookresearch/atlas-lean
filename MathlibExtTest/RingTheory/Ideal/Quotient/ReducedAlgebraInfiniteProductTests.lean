/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraInfiniteProduct

/-! Residue classes of the constant sequence `2` in the product of the rings `ℤ/(2^(n+1))`. -/

open CategoryTheory CommAlgCat

private abbrev factors (i : ℕ) := CommAlgCat.of ℤ (ZMod (2 ^ (i + 1)))
private abbrev productRing := (i : ℕ) → factors i
private def twos : productRing := fun _ ↦ 2
private abbrev twosClass := Ideal.Quotient.mk (nilradical productRing) twos

example (i : ℕ) : reductionPiMap factors twosClass i =
    Ideal.Quotient.mk (nilradical (factors i)) (2 : factors i) :=
  reductionPiMap_mk factors twos i

example : twosClass ∈ RingHom.ker (reductionPiMap factors).toRingHom :=
  RingHom.mem_ker.mpr reductionPiMap_zmod_two_pow_witness.2

example : twosClass ≠ 0 ∧ reductionPiMap factors twosClass = reductionPiMap factors 0 :=
  ⟨reductionPiMap_zmod_two_pow_witness.1,
    reductionPiMap_zmod_two_pow_witness.2.trans (map_zero _).symm⟩

example : reductionPiMap factors twosClass 3 = 0 :=
  congrFun reductionPiMap_zmod_two_pow_witness.2 3

example (i : ℕ) :
    (Pi.evalAlgHom ℤ (fun j ↦ (reductionFunctor ℤ).obj (factors j)) i).comp
      (reductionPiMap factors) =
    ((reductionFunctor ℤ).map (ofHom (Pi.evalAlgHom ℤ (fun j ↦ factors j) i))).hom :=
  evalAlgHom_comp_reductionPiMap factors i

example : ¬ Function.Injective (reductionPiMap factors) :=
  reductionPiMap_zmod_two_pow_not_injective

#print axioms CommAlgCat.reductionPiMap_injective_iff
#print axioms CommAlgCat.reductionPiMap_zmod_two_pow_not_injective
