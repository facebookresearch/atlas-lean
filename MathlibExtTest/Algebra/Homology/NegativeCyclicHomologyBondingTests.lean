/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.Algebra.Homology.NegativeCyclicCompletionFixture
import MathlibExt.Algebra.Homology.ZeroDifferentialHomology

/-!
# Degreewise split negative columns can have nonsurjective homology bonding

For the actual F₂[T]/ℤ product model, width one has zero differential.
In width two, the first coefficient's second entry is the boundary in the
second coefficient's first entry. Forgetting the second column therefore
misses that width-one homology direction. The coordinate quotient has an
actual nullhomotopy after bonding, while its width-one homology map has a
split section. This proves that the degreewise split bonding map is not
epic on homology.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic
open MathlibExtTest.NegativeCyclicCompletionFixture

namespace MathlibExtTest.NegativeCyclicHomologyBondingTests

private abbrev M := model torsion
private abbrev K₁ := FiniteColumns.complex M 1
private abbrev K₂ := FiniteColumns.complex M 2
private abbrev bond := FiniteColumns.bonding M (by decide : 1 ≤ 2)

private def constant : CochainComplex (ModuleCat ℤ) ℤ :=
  CochainComplex.of (fun _ => torsion) (fun _ => 0) (fun _ => by simp)

private theorem constant_d (i j : ℤ) : constant.d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    simp [constant]
  · exact constant.shape _ _ h

private theorem width_one_d (i j : ℤ) : K₁.d i j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    apply ModuleCat.hom_ext
    ext x t
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    simp [K₁, FiniteColumns.complex, CochainComplex.of_d, FiniteColumns.differential,
      FiniteColumns.extend, FiniteColumns.restrict, raw_apply, previous]
  · exact K₁.shape _ _ h

private theorem width_two_boundary (n : ℤ) (x : K₂.X n) :
    ((K₂.d n (n + 1) x) 1).1 = (x 0).2 := by
  simp [K₂, FiniteColumns.complex, CochainComplex.of_d, FiniteColumns.differential,
    FiniteColumns.extend, FiniteColumns.restrict, raw_apply, previous]

private def read : K₁ ⟶ constant :=
  CochainComplex.ofHom
    (fun _ => ModuleCat.ofHom
      { toFun x := (x 0).2
        map_add' := by intro x y; rfl
        map_smul' := by intro r x; rfl })
    (fun n => by rw [constant_d, width_one_d, comp_zero, zero_comp])

private def section : constant ⟶ K₁ :=
  CochainComplex.ofHom
    (fun _ => ModuleCat.ofHom
      { toFun x := fun _ => (0, x)
        map_add' := by intro x y; rfl
        map_smul' := by intro r x; simp })
    (fun n => by rw [constant_d, width_one_d, comp_zero, zero_comp])

private theorem section_read : section ≫ read = 𝟙 constant := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  ext x
  rfl

private def quotient := bond ≫ read

private def boundaryPrimitive : Cochain K₂ constant (-1) :=
  Cochain.mk (fun _ _ _ => ModuleCat.ofHom
    { toFun x := (x 1).1
      map_add' := by intro x y; rfl
      map_smul' := by intro r x; rfl })

private theorem primitive_boundary :
    δ (-1) 0 boundaryPrimitive = Cochain.ofHom quotient := by
  apply Cochain.ext
  intro n m hnm
  obtain rfl : m = n := by omega
  rw [δ_v (-1) 0 rfl boundaryPrimitive n n (by omega) (n - 1) (n + 1) rfl rfl]
  rw [constant_d]
  apply ModuleCat.hom_ext
  ext x
  simp [boundaryPrimitive, Cochain.mk_v, quotient, read, bond,
    FiniteColumns.bonding_f, FiniteColumns.cut, width_two_boundary]

private def quotient_nullhomotopy : Homotopy quotient 0 :=
  (Cochain.equivHomotopy quotient 0).symm
    ⟨boundaryPrimitive, by rw [primitive_boundary]; simp⟩

private theorem read_homology_ne_zero : homologyMap read 0 ≠ 0 := by
  intro hzero
  have h := congrArg (fun f => homologyMap f 0) section_read
  rw [homologyMap_comp, homologyMap_id, hzero, comp_zero] at h
  let e := zeroDifferentialHomologyIso constant 0 constant_d
  have hi : Function.Injective e.inv :=
    (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  have hv := ConcreteCategory.congr_hom h.symm (e.inv (1 : polynomial))
  have he : e.inv (1 : polynomial) = e.inv 0 := by
    simpa only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, map_zero] using hv
  exact one_ne_zero (hi he)

private theorem bonding_homology_not_epi : ¬ Epi (homologyMap bond 0) := by
  intro h
  letI : Epi (homologyMap bond 0) := h
  have hz := quotient_nullhomotopy.homologyMap_eq 0
  have hc : homologyMap bond 0 ≫ homologyMap read 0 = 0 := by
    simpa only [quotient, homologyMap_comp, homologyMap_zero] using hz
  have hr : homologyMap read 0 = 0 := by
    apply (cancel_epi (homologyMap bond 0)).1
    simpa only [comp_zero] using hc
  exact read_homology_ne_zero hr

example : ¬ Module.Flat ℤ polynomial := polynomial_nonflat

example : Epi bond := by infer_instance

example (n : ℤ) : IsSplitEpi (bond.f n) := by
  change IsSplitEpi (FiniteColumns.cut (graded torsion) 0 n (by decide : 1 ≤ 2))
  infer_instance

example : ¬ Epi (homologyMap bond 0) := bonding_homology_not_epi

example : Homotopy quotient 0 := quotient_nullhomotopy

example : homologyMap quotient 0 = 0 := by
  simpa only [homologyMap_zero] using quotient_nullhomotopy.homologyMap_eq 0

example : homologyMap read 0 ≠ 0 := read_homology_ne_zero

example : homologyMap section 0 ≫ homologyMap read 0 = 𝟙 _ := by
  simpa only [homologyMap_comp, homologyMap_id] using
    congrArg (fun f => homologyMap f 0) section_read

example : (((K₂.d 0 1) (fun i : Fin 2 =>
    if i = 0 then ((0, 1) : pair torsion) else 0)) 1).1 = 1 := by
  rw [width_two_boundary]
  simp

example : (read.f 0 (fun _ : Fin 1 => ((0, 1) : pair torsion))) = 1 := rfl

end MathlibExtTest.NegativeCyclicHomologyBondingTests
