/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TensorSixNonexactEdge

/-!
# Nonflat tensor edge controls

The cases retain the original ×6 complex, its zero-degree defect, its
nonzero first-degree comparison, and the selected preservation failure.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.IntegralSixTensor

namespace HomologicalComplex.TensorSixRightExactEdgeTests

open IntegralSixTwoTerm TensorSixNonexactEdge

example : PreservesFiniteColimits functor := inferInstance

example : ¬ Module.Flat ℤ (ZMod 6) := residues_not_flat

example : Mono multiplySix ∧ ¬ Mono (functor.map multiplySix) :=
  ⟨inferInstance, tensor_multiplySix_not_mono⟩

example : functor.map multiplySix = 0 := tensor_multiplySix_zero

example : generator ≠ 0 ∧ integerValueIso.hom generator = (1 : ZMod 6) :=
  ⟨generator_ne_zero, generator_coordinate⟩

example : IsZero (complex.homology 0) := IntegralSixTwoTerm.homologyZero_isZero

example : IntegralSixTwoTerm.oneClass ≠ 0 ∧
    homologyOneIso.hom IntegralSixTwoTerm.oneClass = (1 : ZMod 6) :=
  ⟨IntegralSixTwoTerm.oneClass_ne_zero, IntegralSixTwoTerm.oneClass_coordinate⟩

example : IsZero (functor.obj (complex.homology 0)) ∧ zeroClass ≠ 0 :=
  ⟨tensorHomologyZero_isZero, zeroClass_ne_zero⟩

example : mappedHomologyZeroIso.hom zeroClass = (1 : ZMod 6) := zeroClass_coordinate

example : edgeZero = 0 ∧ Mono edgeZero ∧ ¬ Epi edgeZero ∧ ¬ IsIso edgeZero :=
  ⟨edgeZero_zero, edgeZero_mono, edgeZero_not_epi, edgeZero_not_iso⟩

example : ¬ PreservesLimit (parallelPair (complex.sc 0).fromOpcycles 0) functor :=
  cycleKernel_zero_not_preserved

example : TensorSixNonexactEdge.oneClass ≠ 0 ∧
    mappedHomologyOneIso.hom TensorSixNonexactEdge.oneClass = (1 : ZMod 6) :=
  ⟨TensorSixNonexactEdge.oneClass_ne_zero, TensorSixNonexactEdge.oneClass_coordinate⟩

example : IsIso edgeOne ∧ tensorOneClass ≠ 0 := ⟨inferInstance, tensorOneClass_ne_zero⟩

example : edgeOne tensorOneClass = TensorSixNonexactEdge.oneClass ∧
    mappedHomologyOneIso.hom (edgeOne tensorOneClass) = (1 : ZMod 6) :=
  ⟨edgeOne_class, edgeOne_class_coordinate⟩

end HomologicalComplex.TensorSixRightExactEdgeTests
