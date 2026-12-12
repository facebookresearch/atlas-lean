/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IntegralSixTwoTermHomology
public import MathlibExt.Algebra.Homology.MapHomologyRightExactFunctor

/-!
# A nonflat right-exact edge with a nonzero degree-one control

For F=(ℤ/6)⊗ℤ− and K=(ℤ —×6→ ℤ), F(H⁰(K))=0 whereas
H⁰(F(K))≅ℤ/6. The actual comparison is zero and mono, but not epi or
invertible, and its selected cycle kernel is not preserved. In degree
one the outgoing differential is zero, so selected kernel preservation
is earned and the comparison is an isomorphism. Both degree-one
objects are nonzero copies of ℤ/6; no flatness is assumed or invented.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.TensorSixNonexactEdge

open ModuleCat.IntegralSixTensor IntegralSixTwoTerm
local notation "MC" => ModuleCat.{0} ℤ
local notation "c" => ComplexShape.up ℕ

def mappedComplex : CochainComplex MC ℕ := (functor.mapHomologicalComplex c).obj complex

theorem mapped_d00 : mappedComplex.d 0 0 = 0 := by
  change functor.map (complex.d 0 0) = 0
  rw [complex.shape 0 0 (by decide), functor.map_zero]

theorem mapped_d01 : mappedComplex.d 0 1 = 0 := by
  change functor.map (complex.d 0 1) = 0
  rw [complex_d01, tensor_multiplySix_zero]

theorem mapped_d12 : mappedComplex.d 1 2 = 0 := by
  change functor.map (complex.d 1 2) = 0
  rw [complex_d12, functor.map_zero]

/-- Native fixed-index homology charts compute the new degree-zero cycles. -/
def mappedHomologyZeroIso : mappedComplex.homology 0 ≅ residues := by
  have hp : c.prev (0 : ℕ) = 0 := c.prev_eq_self 0 (by
    change ¬ (c.prev (0 : ℕ) + 1 = 0)
    omega)
  exact mappedComplex.homologyIsoSc' 0 0 1 hp (c.next_eq' rfl) ≪≫
    (ShortComplex.HomologyData.ofZeros (mappedComplex.sc' 0 0 1) mapped_d00 mapped_d01).left.homologyIso ≪≫
      functor.mapIso (eqToIso complex_X_zero) ≪≫ integerValueIso

/-- The corresponding native degree-one computation is also ℤ/6. -/
def mappedHomologyOneIso : mappedComplex.homology 1 ≅ residues :=
  mappedComplex.homologyIsoSc' 0 1 2 (c.prev_eq' rfl) (c.next_eq' rfl) ≪≫
    (ShortComplex.HomologyData.ofZeros (mappedComplex.sc' 0 1 2) mapped_d01 mapped_d12).left.homologyIso ≪≫
      functor.mapIso (eqToIso complex_X_one) ≪≫ integerValueIso

def zeroClass : mappedComplex.homology 0 := mappedHomologyZeroIso.inv (1 : ZMod 6)
def oneClass : mappedComplex.homology 1 := mappedHomologyOneIso.inv (1 : ZMod 6)

theorem zeroClass_coordinate : mappedHomologyZeroIso.hom zeroClass = (1 : ZMod 6) :=
  congrArg (fun f : residues ⟶ residues => f (1 : ZMod 6)) mappedHomologyZeroIso.inv_hom_id

theorem oneClass_coordinate : mappedHomologyOneIso.hom oneClass = (1 : ZMod 6) :=
  congrArg (fun f : residues ⟶ residues => f (1 : ZMod 6)) mappedHomologyOneIso.inv_hom_id

theorem zeroClass_ne_zero : zeroClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : mappedComplex.homology 0 => mappedHomologyZeroIso.hom x) h
  rw [zeroClass_coordinate, map_zero] at hv
  norm_num at hv

theorem oneClass_ne_zero : oneClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : mappedComplex.homology 1 => mappedHomologyOneIso.hom x) h
  rw [oneClass_coordinate, map_zero] at hv
  norm_num at hv

/-- Tensoring the original zero homology still gives the zero object. -/
theorem tensorHomologyZero_isZero : IsZero (functor.obj (complex.homology 0)) :=
  functor.map_isZero IntegralSixTwoTerm.homologyZero_isZero

def edgeZero : functor.obj (complex.homology 0) ⟶ mappedComplex.homology 0 :=
  rightExactHomologyEdge c functor complex 0

theorem edgeZero_zero : edgeZero = 0 := tensorHomologyZero_isZero.eq_of_src _ _

theorem edgeZero_mono : Mono edgeZero := by
  letI := ModuleCat.subsingleton_of_isZero tensorHomologyZero_isZero
  exact (ModuleCat.mono_iff_injective _).mpr (fun _ _ _ => Subsingleton.elim _ _)

/-- The nonzero degree-zero class is outside the image of the actual comparison. -/
theorem edgeZero_not_epi : ¬ Epi edgeZero := by
  intro h
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective _).mp h zeroClass
  letI := ModuleCat.subsingleton_of_isZero tensorHomologyZero_isZero
  have hx0 : x = 0 := Subsingleton.elim _ _
  apply zeroClass_ne_zero
  rw [← hx, hx0, map_zero]

theorem edgeZero_not_iso : ¬ IsIso edgeZero := by
  intro h
  letI := h
  exact edgeZero_not_epi inferInstance

/-- The sharp criterion detects the actual failure of the selected cycle kernel. -/
theorem cycleKernel_zero_not_preserved :
    ¬ PreservesLimit (parallelPair (complex.sc 0).fromOpcycles 0) functor := by
  intro h
  apply edgeZero_not_iso
  exact (rightExactHomologyEdge_isIso_iff_preservesCycleKernel c functor complex 0).mpr h

def edgeOne : functor.obj (complex.homology 1) ⟶ mappedComplex.homology 1 :=
  rightExactHomologyEdge c functor complex 1

/-- The zero outgoing map earns the selected cycle-kernel preservation in degree one. -/
instance edgeOne_isIso : IsIso edgeOne := by
  have hfrom : (complex.sc 1).fromOpcycles = 0 := by
    apply (cancel_epi (complex.sc 1).pOpcycles).mp
    rw [(complex.sc 1).p_fromOpcycles, sc_one_g, Category.comp_zero]
  letI : PreservesLimit (parallelPair (complex.sc 1).fromOpcycles 0) functor :=
    preservesKernel_zero' functor _ hfrom
  exact (rightExactHomologyEdge_isIso_iff_preservesCycleKernel c functor complex 1).mpr inferInstance

/-- Tensor of the original H¹ is nonzero, computed through the earned actual comparison. -/
def tensorHomologyOneIso : functor.obj (complex.homology 1) ≅ residues :=
  asIso edgeOne ≪≫ mappedHomologyOneIso

def tensorOneClass : functor.obj (complex.homology 1) := tensorHomologyOneIso.inv (1 : ZMod 6)

theorem edgeOne_class_coordinate : mappedHomologyOneIso.hom (edgeOne tensorOneClass) = (1 : ZMod 6) :=
  congrArg (fun f : residues ⟶ residues => f (1 : ZMod 6)) tensorHomologyOneIso.inv_hom_id

theorem tensorOneClass_ne_zero : tensorOneClass ≠ 0 := by
  intro h
  have hv := congrArg (fun x : functor.obj (complex.homology 1) => mappedHomologyOneIso.hom (edgeOne x)) h
  rw [edgeOne_class_coordinate, map_zero, map_zero] at hv
  norm_num at hv

theorem edgeOne_class : edgeOne tensorOneClass = oneClass := by
  apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono mappedHomologyOneIso.hom)
  rw [edgeOne_class_coordinate, oneClass_coordinate]

end HomologicalComplex.TensorSixNonexactEdge
