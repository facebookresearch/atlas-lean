/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ChevalleyEilenberg.CyclicFirstFace
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
meta import Mathlib.Tactic.FinCases
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
# Integral cyclic and exterior formulas on a nonfree projective Lie module

Let R = ℤ × ℤ act on A = Mat₂(ℤ) through the first factor. Entrywise inclusion into
Mat₂(R) has an R-linear retraction, so A is projective. The second idempotent
annihilates A, which proves that A is not free over R.

The units E₀₁ and E₁₀ have commutator E₀₀ − E₁₁. Degreewise native cokernel maps
detect their signed cyclic classes by 1 and −1. Full alternation has value 2,
whereas the fixed-first tail has value 1. The actual first-face value is 1,
the Connes boundary of the full exterior word has value 2, and the CE boundary
has value −1. No integer is inverted, and no homology comparison is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ChevalleyEilenberg
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.Matrix
open scoped BigOperators TensorProduct

namespace IntegralCyclicNonfreeTests

private abbrev R := ℤ × ℤ
private abbrev A := Matrix (Fin 2) (Fin 2) ℤ
private abbrev B := Matrix (Fin 2) (Fin 2) R

private instance : Algebra R ℤ := (RingHom.fst ℤ ℤ).toAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev Z := ModuleCat.of R ℤ
private abbrev «Cλ» := NonUnital.connesComplex R A
private abbrev f := (NonUnital.cyclicBicomplex R A).d 1 0

private def inclusion : A →ₗ[R] B where
  toFun X i j := (X i j, 0)
  map_add' _ _ := rfl
  map_smul' r X := by
    apply Matrix.ext
    intro i j
    apply Prod.ext
    · rfl
    · change (0 : ℤ) = r.2 * 0
      exact (mul_zero r.2).symm

private def projection : B →ₗ[R] A where
  toFun X i j := (X i j).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma split : projection.comp inclusion = LinearMap.id := by
  ext X i j
  rfl

private instance : Module.Projective R A :=
  Module.Projective.of_split inclusion projection split

private lemma notFree : ¬ Module.Free R A := by
  intro h
  let : Module.Free R A := h
  have he : ((0, 1) : R) = 0 :=
    eq_of_smul_eq_smul (α := A) (fun X => by
      ext i j
      change (0 : ℤ) * X i j = 0 * X i j
      rfl)
  exact (by decide : (1 : ℤ) ≠ 0) (congrArg Prod.snd he)

private abbrev x : A := Matrix.single 0 1 1
private abbrev y : A := Matrix.single 1 0 1
private abbrev diagonal : A := Matrix.single 0 0 1 - Matrix.single 1 1 1
private abbrev pair : Fin 2 → A := Fin.cons x (fun _ : Fin 1 => y)
private abbrev word (a b : A) : A ⊗[R] TensorPower R 1 A :=
  a ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => b)

private lemma xy : x * y = Matrix.single 0 0 (1 : ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [x, y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

private lemma yx : y * x = Matrix.single 1 1 (1 : ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [x, y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]

private lemma bracket_pair : ⁅x, y⁆ = diagonal := by
  rw [LieRing.of_associative_ring_bracket, xy, yx]

private def coordinate (i j : Fin 2) : A →ₗ[R] ℤ where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def alternatingPair : A →ₗ[R] A →ₗ[R] ℤ where
  toFun X :=
    { toFun Y := X 0 1 * Y 1 0 - X 1 0 * Y 0 1
      map_add' Y W := by
        simp only [Matrix.add_apply]
        ring
      map_smul' r Y := by
        change X 0 1 * (r.1 * Y 1 0) - X 1 0 * (r.1 * Y 0 1) =
          r.1 * (X 0 1 * Y 1 0 - X 1 0 * Y 0 1)
        ring }
  map_add' X W := by
    ext Y
    change (X 0 1 + W 0 1) * Y 1 0 - (X 1 0 + W 1 0) * Y 0 1 =
      (X 0 1 * Y 1 0 - X 1 0 * Y 0 1) + (W 0 1 * Y 1 0 - W 1 0 * Y 0 1)
    ring
  map_smul' r X := by
    ext Y
    change (r.1 * X 0 1) * Y 1 0 - (r.1 * X 1 0) * Y 0 1 =
      r.1 * (X 0 1 * Y 1 0 - X 1 0 * Y 0 1)
    ring

private def raw0 : A ⊗[R] TensorPower R 0 A →ₗ[R] ℤ :=
  (coordinate 0 0).comp
    ((TensorProduct.rid R A).toLinearMap.comp
      (TensorProduct.map LinearMap.id
        (PiTensorProduct.isEmptyEquiv (R := R) (s := fun _ : Fin 0 => A)
          (Fin 0)).toLinearMap))

private def raw1 : A ⊗[R] TensorPower R 1 A →ₗ[R] ℤ :=
  (TensorProduct.lift alternatingPair).comp
    (TensorProduct.map LinearMap.id
      (PiTensorProduct.subsingletonEquiv (R := R)
        (s := fun _ : Fin 1 => A) (0 : Fin 1)).toLinearMap)

@[simp]
private lemma raw0_tprod (a : A) (b : Fin 0 → A) :
    raw0 (a ⊗ₜ[R] PiTensorProduct.tprod R b) = a 0 0 := by
  simp only [raw0, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, PiTensorProduct.isEmptyEquiv_apply_tprod,
    TensorProduct.rid_tmul, one_smul]
  rfl

@[simp]
private lemma raw1_tprod (a : A) (b : Fin 1 → A) :
    raw1 (a ⊗ₜ[R] PiTensorProduct.tprod R b) =
      a 0 1 * b 0 1 0 - a 1 0 * b 0 0 1 := by
  simp only [raw1, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, PiTensorProduct.subsingletonEquiv_apply_tprod,
    TensorProduct.lift.tmul]
  rfl

private lemma cyclic_one (a : A) (b : Fin 1 → A) :
    TensorPower.consCyclicOperator R A 1 (a ⊗ₜ[R] PiTensorProduct.tprod R b) =
      -(b 0 ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => a)) := by
  have hb : b = fun _ => b 0 := by
    funext i
    exact congrArg b (Subsingleton.elim i 0)
  let v : Fin 2 → A := Fin.cons a (fun _ : Fin 1 => b 0)
  have ht : (fun i : Fin 1 => v i.castSucc) = fun _ : Fin 1 => a := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have h := TensorPower.consCyclicOperator_tmul R A 1 v
  change TensorPower.consCyclicOperator R A 1
      (a ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => b 0)) =
    (-1 : R) ^ 1 • (b 0 ⊗ₜ[R] PiTensorProduct.tprod R
      (fun i : Fin 1 => v i.castSucc)) at h
  rw [ht, pow_one] at h
  change TensorPower.consCyclicOperator R A 1
      (a ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => b 0)) =
    ((-1 : R) • b 0) ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => a) at h
  have hn : (-1 : R) • b 0 = -(b 0) := by
    ext i j
    change (-1 : ℤ) * b 0 i j = -(b 0 i j)
    exact neg_one_mul _
  rw [hn, TensorProduct.neg_tmul] at h
  have he : a ⊗ₜ[R] PiTensorProduct.tprod R b =
      a ⊗ₜ[R] PiTensorProduct.tprod R (fun _ : Fin 1 => b 0) :=
    congrArg (fun t : Fin 1 → A => a ⊗ₜ[R] PiTensorProduct.tprod R t) hb
  exact (congrArg (TensorPower.consCyclicOperator R A 1) he).trans h

private lemma raw0_relation :
    raw0.comp (1 - TensorPower.consCyclicOperator R A 0) = 0 := by
  apply LinearMap.ext
  intro z
  change raw0 (z - TensorPower.consCyclicOperator R A 0 z) = 0
  rw [TensorPower.consCyclicOperator_zero]
  change raw0 (z - z) = 0
  rw [sub_self, map_zero]

private lemma raw1_relation :
    raw1.comp (1 - TensorPower.consCyclicOperator R A 1) = 0 := by
  apply TensorProduct.ext
  apply LinearMap.ext
  intro a
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro b
  change raw1 ((a ⊗ₜ[R] PiTensorProduct.tprod R b) -
    TensorPower.consCyclicOperator R A 1 (a ⊗ₜ[R] PiTensorProduct.tprod R b)) = 0
  rw [cyclic_one, map_sub, map_neg, raw1_tprod, raw1_tprod]
  ring

-- The only descent condition is the computed vanishing on the actual cyclic relation.
private def quotientDesc (n : ℕ) (d : A ⊗[R] TensorPower R n A →ₗ[R] ℤ)
    (hd : d.comp (1 - TensorPower.consCyclicOperator R A n) = 0) : «Cλ».X n ⟶ Z :=
  (NonUnital.connesComplexXIsoCokernel R A n).hom ≫
    cokernel.desc (f.f n) (ModuleCat.ofHom d) (by
      apply ModuleCat.hom_ext
      change d.comp (f.f n).hom = 0
      rw [NonUnital.connesComplex_levelMap R A n]
      exact hd)

private lemma quotientDesc_projection (n : ℕ)
    (d : A ⊗[R] TensorPower R n A →ₗ[R] ℤ)
    (hd : d.comp (1 - TensorPower.consCyclicOperator R A n) = 0) :
    connesProjection R A n ≫ quotientDesc n d hd = ModuleCat.ofHom d := by
  let e : «Cλ».X n ≅ cokernel (f.f n) := NonUnital.connesComplexXIsoCokernel R A n
  let t : cokernel (f.f n) ⟶ Z := cokernel.desc (f.f n) (ModuleCat.ofHom d) (by
    apply ModuleCat.hom_ext
    change d.comp (f.f n).hom = 0
    rw [NonUnital.connesComplex_levelMap R A n]
    exact hd)
  have hπ : cokernel.π (f.f n) ≫ e.inv = connesProjection R A n := by
    exact π_comp_cokernelComparison f
      (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n)
  have hp : connesProjection R A n ≫ e.hom = cokernel.π (f.f n) := by
    apply (cancel_mono e.inv).1
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hπ.symm
  change connesProjection R A n ≫ (e.hom ≫ t) = ModuleCat.ofHom d
  rw [← Category.assoc, hp]
  exact cokernel.π_desc (f.f n) (ModuleCat.ofHom d) _

private abbrev detector0 := quotientDesc 0 raw0 raw0_relation
private abbrev detector1 := quotientDesc 1 raw1 raw1_relation

@[simp]
private lemma detector0_tprod (a : A) (b : Fin 0 → A) :
    detector0.hom (connesRepresentative R A 0 (a ⊗ₜ[R] PiTensorProduct.tprod R b)) =
      a 0 0 := by
  have h := congrArg (fun g => g.hom (a ⊗ₜ[R] PiTensorProduct.tprod R b))
    (quotientDesc_projection 0 raw0 raw0_relation)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    connesRepresentative, raw0_tprod] using h

@[simp]
private lemma detector1_tprod (a : A) (b : Fin 1 → A) :
    detector1.hom (connesRepresentative R A 1 (a ⊗ₜ[R] PiTensorProduct.tprod R b)) =
      a 0 1 * b 0 1 0 - a 1 0 * b 0 0 1 := by
  have h := congrArg (fun g => g.hom (a ⊗ₜ[R] PiTensorProduct.tprod R b))
    (quotientDesc_projection 1 raw1 raw1_relation)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    connesRepresentative, raw1_tprod] using h

private lemma word_xy_value :
    detector1.hom (connesRepresentative R A 1 (word x y)) = 1 := by
  have h := detector1_tprod x (fun _ : Fin 1 => y)
  change detector1.hom (connesRepresentative R A 1 (word x y)) = _ at h
  exact h.trans (by norm_num [x, y, Matrix.single_apply])

private lemma word_yx_value :
    detector1.hom (connesRepresentative R A 1 (word y x)) = -1 := by
  have h := detector1_tprod y (fun _ : Fin 1 => x)
  change detector1.hom (connesRepresentative R A 1 (word y x)) = _ at h
  exact h.trans (by norm_num [x, y, Matrix.single_apply])

private lemma tail_value : detector1.hom (cyclicTailSum R A 1 pair) = 1 := by
  simpa [cyclicTailSum, pair, word] using word_xy_value

private lemma full_value :
    detector1.hom (cyclicFullExterior R A 1 (exteriorPower.ιMulti R 2 pair)) = 2 := by
  rw [cyclicFullExterior_eq_factor_tail, map_nsmul, tail_value]
  norm_num

private lemma ici_one : Finset.Ici (0 : Fin 1) = Finset.univ := by
  ext i
  simp

private lemma bracket_value :
    detector0.hom (cyclicTailProductUncurry R A 0 pair) = 1 := by
  have hd (b : Fin 0 → A) :
      detector0.hom (connesRepresentative R A 0
        (diagonal ⊗ₜ[R] PiTensorProduct.tprod R b)) = 1 := by
    have h := detector0_tprod diagonal b
    exact h.trans (by norm_num [diagonal, Matrix.single_apply])
  rw [cyclicTailProductUncurry_pure]
  simpa [ici_one, cyclicTailSum, pair, bracket_pair] using
    hd (fun j : Fin 0 => Fin.tail (fun _ : Fin 1 => y) j)

private lemma first_face_value :
    detector0.hom (connesRepresentative R A 0
      ((NonUnital.regularFace R A 0 0).hom (cyclicFullTensor R A 1 pair))) = 1 := by
  rw [cyclicFullTensor_firstFace]
  exact bracket_value

private lemma connes_boundary_value :
    detector0.hom ((«Cλ».d 1 0).hom
      (cyclicFullExterior R A 1 (exteriorPower.ιMulti R 2 pair))) = 2 := by
  rw [cyclicFullTensor_boundary_first, map_nsmul, first_face_value]
  norm_num

private lemma ce_boundary_value :
    detector0.hom (cyclicFullExterior R A 0
      (differential R A 1 (exteriorPower.ιMulti R 2 pair))) = -1 := by
  have h := congrArg detector0.hom
    (cyclicFullExterior_positive_boundary_factor R A 0 pair)
  have hn : -(detector0.hom (cyclicFullExterior R A 0
      (differential R A 1 (exteriorPower.ιMulti R 2 pair)))) = 1 := by
    have h' := h
    simp only [map_neg, Nat.zero_add, one_nsmul] at h'
    change -(detector0.hom (cyclicFullExterior R A 0
      (differential R A 1 (exteriorPower.ιMulti R 2 pair)))) =
        detector0.hom (cyclicTailProductUncurry R A 0 pair) at h'
    exact h'.trans bracket_value
  calc
    _ = -(-(detector0.hom (cyclicFullExterior R A 0
        (differential R A 1 (exteriorPower.ιMulti R 2 pair))))) := (neg_neg _).symm
    _ = -1 := congrArg (fun z : ℤ => -z) hn

example : Module.Projective R A := inferInstance
example : ¬ Module.Free R A := notFree

example : ⁅x, y⁆ 0 0 = 1 ∧ ⁅x, y⁆ 1 1 = -1 := by
  rw [bracket_pair]
  norm_num [diagonal, Matrix.single_apply]

example : ⁅x, y⁆ ≠ 0 := by
  intro h
  have hv := congrArg (fun m : A => m 0 0) h
  rw [bracket_pair] at hv
  norm_num [diagonal, Matrix.single_apply] at hv

example : (Equiv.Perm.cyclicFirstEquiv 1 (1, 1)).sign = (-1 : ℤˣ) := by
  rw [Equiv.Perm.cyclicFirstEquiv_sign]
  simp

example : detector1.hom (connesRepresentative R A 1 (word x y)) = 1 := word_xy_value

example : detector1.hom (connesRepresentative R A 1 (word y x)) = -1 := word_yx_value

example : connesRepresentative R A 1 (word x y) =
    -connesRepresentative R A 1 (word y x) := by
  have h := connesRepresentative_cyclic R A 1 (word x y)
  rw [cyclic_one, map_neg] at h
  exact h.symm

example : connesRepresentative R A 1 (word x y) ≠ 0 := by
  intro h
  have hv := congrArg detector1.hom h
  rw [word_xy_value, map_zero] at hv
  exact one_ne_zero hv

example : detector1.hom (cyclicTailSum R A 1 pair) = 1 := tail_value

example : detector1.hom
    (cyclicFullExterior R A 1 (exteriorPower.ιMulti R 2 pair)) = 2 := full_value

example : cyclicFullExterior R A 1 (exteriorPower.ιMulti R 2 pair) ≠
    cyclicTailSum R A 1 pair := by
  intro h
  have hv := congrArg detector1.hom h
  rw [full_value, tail_value] at hv
  norm_num at hv

example : TensorPower.consCyclicOperator R A 1 (cyclicFullTensor R A 1 pair) =
    cyclicFullTensor R A 1 pair :=
  cyclicFullTensor_cyclic R A 1 pair

example : detector0.hom (connesRepresentative R A 0
    ((NonUnital.regularFace R A 0 0).hom (cyclicFullTensor R A 1 pair))) = 1 :=
  first_face_value

example : detector0.hom ((«Cλ».d 1 0).hom
    (cyclicFullExterior R A 1 (exteriorPower.ιMulti R 2 pair))) = 2 :=
  connes_boundary_value

example : («Cλ».d 1 0).hom
    (cyclicFullExterior R A 1 (exteriorPower.ιMulti R 2 pair)) ≠ 0 := by
  intro h
  have hv := congrArg detector0.hom h
  rw [connes_boundary_value, map_zero] at hv
  norm_num at hv

example : detector0.hom (cyclicFullExterior R A 0
    (differential R A 1 (exteriorPower.ιMulti R 2 pair))) = -1 :=
  ce_boundary_value

example : TensorPower.consCyclicOperator R ℤ 1
    (generalizedTrace R (Fin 2) 1 (word x y)) =
      generalizedTrace R (Fin 2) 1 (TensorPower.consCyclicOperator R A 1 (word x y)) :=
  LinearMap.congr_fun (generalizedTrace_cyclic R ℤ (Fin 2) 1) (word x y)

end IntegralCyclicNonfreeTests
