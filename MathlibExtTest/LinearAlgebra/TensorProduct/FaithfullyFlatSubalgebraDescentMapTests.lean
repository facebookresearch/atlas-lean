/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatSubalgebraDescentMap
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.RingTheory.Flat.TorsionFree

/-!
The split coefficient algebra has two independent coordinates. Projection from a
three-coordinate algebra forgets the first coordinate, and maps the subalgebra with
last two coordinates equal onto the diagonal in the two-coordinate algebra.
-/

open scoped TensorProduct
open Subalgebra

noncomputable section

namespace FaithfullyFlatSubalgebraDescentMapTests

private abbrev R := ℚ
private abbrev B := R × R
private abbrev Target := R × R
private abbrev Source := R × Target
private def project : Source →ₐ[R] Target := AlgHom.snd R R Target
private def extendProject : B ⊗[R] Source →ₐ[B] B ⊗[R] Target :=
  Algebra.TensorProduct.map (AlgHom.id B B) project
private abbrev diagonal : Subalgebra R Target := ⊥
private def V : Subalgebra R Source := diagonal.comap project
private def U : Subalgebra B (B ⊗[R] Source) := V.baseChange B
private def image : Subalgebra B (B ⊗[R] Target) := U.map extendProject

private instance : Module.Free R B := Module.Free.of_basis (Module.Basis.finTwoProd R)

private def coeff (i : Bool) : B →ₐ[R] R :=
  if i then AlgHom.snd R R R else AlgHom.fst R R R
private def e (i : Bool) : B := if i then (0, 1) else (1, 0)

private def readComponent (M : Type*) [Ring M] [Algebra R M] (i : Bool) : B ⊗[R] M →ₐ[R] M :=
  (Algebra.TensorProduct.lid R M).toAlgHom.comp
    (Algebra.TensorProduct.map (coeff i) (AlgHom.id R M))

private theorem readComponent_tmul {M : Type*} [Ring M] [Algebra R M]
    (i : Bool) (b : B) (m : M) : readComponent M i (b ⊗ₜ[R] m) = coeff i b • m := rfl

private theorem readComponent_project (i : Bool) (z : B ⊗[R] Source) :
    readComponent Target i (extendProject z) = project (readComponent Source i z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b x =>
    rw [show extendProject (b ⊗ₜ[R] x) = b ⊗ₜ[R] project x from rfl,
      readComponent_tmul, readComponent_tmul, map_smul]

private theorem readComponent_mem (i : Bool) {z : B ⊗[R] Source} (hz : z ∈ U) :
    readComponent Source i z ∈ V := by
  change z ∈ (Algebra.TensorProduct.map (AlgHom.id B B) V.val).range at hz
  obtain ⟨x, rfl⟩ := hz
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using V.add_mem hx hy
  | tmul b x =>
    change readComponent Source i (b ⊗ₜ[R] (x : Source)) ∈ V
    rw [readComponent_tmul]
    exact V.smul_mem x.property _

private theorem readImage_mem (i : Bool) {z : B ⊗[R] Target} (hz : z ∈ image) :
    readComponent Target i z ∈ diagonal := by
  obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hz
  rw [readComponent_project]
  exact readComponent_mem i hy

private def first : Source := (7, (2, 2))
private def second : Source := (11, (3, 3))
private theorem first_mem : first ∈ V := Algebra.mem_bot.mpr ⟨2, rfl⟩
private theorem second_mem : second ∈ V := Algebra.mem_bot.mpr ⟨3, rfl⟩

example : project (1, (2, 2)) = project first ∧ (1, (2, 2)) ≠ first := by
  exact ⟨rfl, fun h ↦ (by decide : (1 : R) ≠ 7) (congrArg Prod.fst h)⟩

private def mixed : B ⊗[R] Source := e false ⊗ₜ[R] first + e true ⊗ₜ[R] second

/-- The native image has different nonzero readings in its two split components. -/
example : extendProject mixed ∈ image ∧
    readComponent Target false (extendProject mixed) = (2, 2) ∧
    readComponent Target true (extendProject mixed) = (3, 3) := by
  refine ⟨mem_map.mpr ⟨mixed, U.add_mem (V.tmul_mem_baseChange first_mem _)
    (V.tmul_mem_baseChange second_mem _), rfl⟩, ?_, ?_⟩ <;>
  simp [mixed, extendProject, readComponent_tmul, e, coeff, first, second, project]

/-- The unit coefficient carries the selected source point into the native contraction. -/
private theorem first_mem_contract : first ∈ tensorContract U :=
  (mem_tensorContract _ _).mpr (V.tmul_mem_baseChange first_mem 1)

example : (2, 2) ∈ (tensorContract U).map project :=
  mem_map.mpr ⟨first, first_mem_contract, rfl⟩

example : (2, 2) ∈ tensorContract image := by
  apply (mem_tensorContract _ _).mpr
  exact mem_map.mpr ⟨(1 : B) ⊗ₜ[R] first, V.tmul_mem_baseChange first_mem 1, rfl⟩

private theorem off_diagonal : (2, 3) ∉ diagonal := by
  intro h
  obtain ⟨r, hr⟩ := Algebra.mem_bot.mp h
  exact (by decide : (2 : R) ≠ 3) ((congrArg Prod.fst hr).symm.trans (congrArg Prod.snd hr))

example : (2, 3) ∉ tensorContract image := by
  intro h
  have he := readImage_mem false ((mem_tensorContract _ _).mp h)
  rw [readComponent_tmul, map_one, one_smul] at he
  exact off_diagonal he

example : (2, 3) ∉ (tensorContract U).map project := by
  rintro ⟨x, hx, hp⟩
  have he := readComponent_mem false ((mem_tensorContract _ _).mp hx)
  rw [readComponent_tmul, map_one, one_smul] at he
  exact off_diagonal (hp ▸ he)

private theorem ranges : (tensorExtendFirst U).range = (tensorExtendSecond U).range :=
  tensorExtend_ranges_eq_of_baseChange V

example : (tensorExtendFirst image).range = (tensorExtendSecond image).range :=
  tensorExtend_ranges_eq_map U project ranges

example : tensorContract image = (tensorContract U).map project :=
  tensorContract_map_of_ranges_eq U project ranges

#print axioms map_baseChange_tensor
#print axioms tensorExtend_ranges_eq_map
#print axioms tensorContract_map_of_ranges_eq

end FaithfullyFlatSubalgebraDescentMapTests

namespace NonflatSubalgebraImageTests

private abbrev K := ZMod 5
private def project : ℤ × ℤ →ₐ[ℤ] ℤ := AlgHom.snd ℤ ℤ ℤ
private def extendProject : K ⊗[ℤ] (ℤ × ℤ) →ₐ[K] K ⊗[ℤ] ℤ :=
  Algebra.TensorProduct.map (AlgHom.id K K) project
private abbrev V : Subalgebra ℤ (ℤ × ℤ) := ⊥
private def U : Subalgebra K (K ⊗[ℤ] (ℤ × ℤ)) := V.baseChange K
private def image : Subalgebra K (K ⊗[ℤ] ℤ) := U.map extendProject

/-- Multiplication by `5` is injective on a flat `ℤ`-module, but not on `ZMod 5`. -/
example : ¬ Module.Flat ℤ K := by
  intro hflat
  let _ := hflat
  have h := Module.Flat.isSMulRegular_of_isRegular (M := K)
    (IsRegular.of_ne_zero (by decide : (5 : ℤ) ≠ 0))
  exact (by decide : (1 : K) ≠ 0) (h (by decide : (5 : ℤ) • (1 : K) = (5 : ℤ) • (0 : K)))

/-- Projection of the diagonal point sends the tensor with coefficient `4` to `2` modulo `5`. -/
example : extendProject ((4 : K) ⊗ₜ[ℤ] ((3, 3) : ℤ × ℤ)) ∈ image ∧
    Algebra.TensorProduct.rid ℤ K K (extendProject ((4 : K) ⊗ₜ[ℤ] ((3, 3) : ℤ × ℤ))) = 2 := by
  have hm : ((3, 3) : ℤ × ℤ) ∈ V := Algebra.mem_bot.mpr ⟨3, rfl⟩
  refine ⟨mem_map.mpr ⟨_, V.tmul_mem_baseChange hm 4, rfl⟩, ?_⟩
  rw [extendProject, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.rid_tmul]
  change (3 : ℤ) • (4 : K) = 2
  decide

example : (tensorExtendFirst image).range = (tensorExtendSecond image).range :=
  tensorExtend_ranges_eq_map U project (tensorExtend_ranges_eq_of_baseChange V)

end NonflatSubalgebraImageTests
