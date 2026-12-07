/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroWidePullbackMultiplication
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Matrix.Basis
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
Three copies of the projection `B × (B × B) → B`, with `B` the dual numbers over `ZMod 4`,
have a common mixed product `2ε` in the base. The two other entries in the factors have
products `(2ε,0)`, `(0,2ε)`, and `(2ε,2ε)`, respectively.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open scoped DualNumber RingObj CommRingObj

namespace SquareZeroWidePullbackMultiplicationTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev K := ZMod 4
private abbrev B := DualNumber K
private abbrev F := B × (B × B)
private abbrev J := Fin 3
private abbrev P := B × (J → B × B)
private abbrev T := 𝟙_ Type
private abbrev D (A : Type) [CommRing A] := firstOrderInfinitesimals A

private def internal {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') : A ⟶ A' :=
  ↾fun x ↦ f x

private instance {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') :
    IsRingHom (internal f) where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_add x.1 x.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun x ↦ f.map_mul x.1 x.2)

private def factorRing (j : J) : P →+* F where
  toFun x := (x.1, x.2 j)
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private abbrev f (_ : J) : F ⟶ B := internal (RingHom.fst B (B × B))
private abbrev b : P ⟶ B := internal (RingHom.fst B (J → B × B))
private abbrev p (j : J) := internal (factorRing j)
private theorem compatible (j : J) : p j ≫ f j = b := rfl

private def carrierLimit : IsLimit (WidePullbackCone.mk b p compatible) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ ↾fun x ↦ (s.base x, fun j ↦ (s.π j x).2)) ?_ ?_ ?_
  · intro s
    rfl
  · intro s j
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) (s.condition j)).symm rfl
  · intro s m hb hp
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (congrArg (fun k : s.pt ⟶ B ↦ k x) hb)
      (funext fun j ↦ congrArg (fun k : s.pt ⟶ F ↦ (k x).2) (hp j))

private def aux (j : J) : B × B :=
  (if j = 1 then 0 else ε, if j = 0 then 0 else ε)

private def x : P := (2, fun _ ↦ (2, 2))
private def y : P := (ε, aux)

private theorem two_sq : (2 : B) * 2 = 0 := by apply TrivSqZeroExt.ext <;> decide
private theorem x_sq : x * x = 0 :=
  Prod.ext two_sq (funext fun _ ↦ Prod.ext two_sq two_sq)
private theorem aux_sq (j : J) : aux j * aux j = 0 := by
  fin_cases j <;> apply Prod.ext <;> apply TrivSqZeroExt.ext <;> decide
private theorem y_sq : y * y = 0 := Prod.ext DualNumber.eps_mul_eps (funext aux_sq)

private def point (a : P) (ha : a * a = 0) : T ⟶ D P :=
  lift (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ fun _ ↦ ha)

private theorem point_read (a : P) (ha : a * a = 0) : ι P (point a ha PUnit.unit) = a :=
  congrArg (fun k : T ⟶ P ↦ k PUnit.unit) (lift_ι _ _)

private def input : D P ⊗ D P := (point x x_sq PUnit.unit, point y y_sq PUnit.unit)
private abbrev arrows (j : J) := map (f j)
private abbrev Q := widePullback (D B) (fun _ : J ↦ D F) arrows
private abbrev qb := WidePullback.base arrows
private abbrev qp := WidePullback.π arrows
private abbrev comparison : D P ≅ Q := diskWidePullbackIso compatible carrierLimit

private theorem multiply_read {A : Type} [CommRing A] (u v : D A) :
    ι A (multiply A ((u, v) : D A ⊗ D A)) = ι A u * ι A v :=
  congrArg (fun k : D A ⊗ D A ⟶ A ↦ k (u, v)) (multiply_ι A)

private theorem base_compare (z : D P) : ι B (qb (comparison.hom z)) = b (ι P z) := by
  have he := (diskWidePullbackIso_hom_base_assoc compatible carrierLimit (ι B)).trans (map_ι b)
  exact congrArg (fun k : D P ⟶ B ↦ k z) he

private theorem factor_compare (j : J) (z : D P) : ι F (qp j (comparison.hom z)) = p j (ι P z) := by
  have he := (diskWidePullbackIso_hom_π_assoc compatible carrierLimit j (ι F)).trans (map_ι (p j))
  exact congrArg (fun k : D P ⟶ F ↦ k z) he

private def read (z : Q) : K × (J → K × (K × K)) :=
  ((ι B (qb z)).snd, fun j ↦
    let v := ι F (qp j z)
    (v.1.snd, (v.2.1.snd, v.2.2.snd)))

private def expected (j : J) : K × (K × K) := (2, (if j = 1 then 0 else 2, if j = 0 then 0 else 2))

-- Compute the carrier disk product before making the comparison.
example : read ((multiply P ≫ comparison.hom) input) = (2, expected) := by
  change read (comparison.hom (multiply P input)) = (2, expected)
  unfold read
  simp only [base_compare, factor_compare, input, multiply_read, point_read]
  apply Prod.ext
  · decide
  · funext j
    fin_cases j <;> decide

private theorem base_product (u v : Q) :
    qb (diskWidePullbackMultiply f ((u, v) : Q ⊗ Q)) = multiply B (qb u, qb v) := by
  have he : diskWidePullbackMultiply f ≫ qb = (qb ⊗ₘ qb) ≫ multiply B := by
    rw [diskWidePullbackMultiply, WidePullback.lift_base]
  exact congrArg (fun k : Q ⊗ Q ⟶ D B ↦ k (u, v)) he

private theorem factor_product (j : J) (u v : Q) :
    qp j (diskWidePullbackMultiply f ((u, v) : Q ⊗ Q)) = multiply F (qp j u, qp j v) := by
  have he : diskWidePullbackMultiply f ≫ qp j = (qp j ⊗ₘ qp j) ≫ multiply F := by
    rw [diskWidePullbackMultiply, WidePullback.lift_π]
  exact congrArg (fun k : Q ⊗ Q ⟶ D F ↦ k (u, v)) he

-- Compute the base and three separate products through the actual wide lift.
example : read (((comparison.hom ⊗ₘ comparison.hom) ≫ diskWidePullbackMultiply f) input) =
    (2, expected) := by
  let u := comparison.hom (point x x_sq PUnit.unit)
  let v := comparison.hom (point y y_sq PUnit.unit)
  change read (diskWidePullbackMultiply f (u, v)) = (2, expected)
  unfold read
  simp only [base_product, factor_product, multiply_read, u, v, base_compare, factor_compare,
    point_read]
  apply Prod.ext
  · decide
  · funext j
    fin_cases j <;> decide

example : multiply P ≫ comparison.hom =
    (comparison.hom ⊗ₘ comparison.hom) ≫ diskWidePullbackMultiply f :=
  multiply_diskWidePullbackIso_hom compatible carrierLimit

example : multiply P ≫ comparison.hom =
    (comparison.hom ⊗ₘ comparison.hom) ≫ diskWidePullbackMultiplyAt f 1 :=
  multiply_diskWidePullbackIso_hom_at compatible carrierLimit 1

section MatrixTarget

private abbrev Mat := Matrix (Fin 2) (Fin 2) B
private instance : RingObj (C := Type) Mat := PointwiseRingTest.typeRingObj Mat
private abbrev scalarRing : B →+* Mat := Matrix.scalar (Fin 2)
private def scalarArrow : B ⟶ Mat := ↾fun x ↦ scalarRing x

private instance : IsRingHom scalarArrow where
  zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ scalarRing.map_zero)
  one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ scalarRing.map_one)
  add_hom := ConcreteCategory.hom_ext _ _ (fun t ↦ scalarRing.map_add t.1 t.2)
  mul_hom := ConcreteCategory.hom_ext _ _ (fun t ↦ scalarRing.map_mul t.1 t.2)

private instance : Mono scalarArrow := by
  apply (CategoryTheory.mono_iff_injective scalarArrow).2
  intro t u he
  have hd := congrArg (fun m : Mat ↦ m 0 0) he
  simpa [scalarArrow, scalarRing, Matrix.scalar_apply] using hd

private abbrev fm (j : J) := f j ≫ scalarArrow
private abbrev bm := b ≫ scalarArrow
private theorem compatibleMat (j : J) : p j ≫ fm j = bm := by
  simpa only [Category.assoc] using congrArg (fun k : P ⟶ B ↦ k ≫ scalarArrow) (compatible j)

private def stripScalar (s : WidePullbackCone fm) : WidePullbackCone f :=
  WidePullbackCone.mk (s.π 0 ≫ f 0) s.π (by
    intro j
    apply (cancel_mono scalarArrow).mp
    simpa only [Category.assoc] using (s.condition j).trans (s.condition 0).symm)

private def carrierLimitMat : IsLimit (WidePullbackCone.mk bm p compatibleMat) := by
  refine WidePullbackCone.IsLimit.mk _ (fun s ↦ carrierLimit.lift (stripScalar s)) ?_ ?_ ?_
  · intro s
    have hb := carrierLimit.fac (stripScalar s) none
    change carrierLimit.lift (stripScalar s) ≫ b = s.π 0 ≫ f 0 at hb
    change carrierLimit.lift (stripScalar s) ≫ (b ≫ scalarArrow) = s.base
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k : s.pt ⟶ B ↦ k ≫ scalarArrow) hb).trans
        ((Category.assoc _ _ _).trans (s.condition 0)))
  · intro s j
    exact carrierLimit.fac (stripScalar s) (some j)
  · intro s m hb hπ
    apply WidePullbackCone.IsLimit.hom_ext carrierLimit
    · apply (cancel_mono scalarArrow).mp
      have hl := carrierLimit.fac (stripScalar s) none
      change carrierLimit.lift (stripScalar s) ≫ b = s.π 0 ≫ f 0 at hl
      change (m ≫ b) ≫ scalarArrow = (carrierLimit.lift (stripScalar s) ≫ b) ≫ scalarArrow
      exact (Category.assoc _ _ _).trans (hb.trans ((s.condition 0).symm.trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (fun k : s.pt ⟶ B ↦ k ≫ scalarArrow) hl.symm))))
    · intro j
      exact (hπ j).trans (carrierLimit.fac (stripScalar s) (some j)).symm

example : ¬ ∀ u v : Mat, u * v = v * u := by
  intro he
  have hd := congrArg (fun m : Mat ↦ m 0 0) (he (Matrix.single 0 1 1) (Matrix.single 1 0 1))
  have hbad : (1 : B) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single] using hd
  exact (by decide : (1 : K) ≠ 0) (congrArg TrivSqZeroExt.fst hbad)

private abbrev am (j : J) := map (fm j)
private abbrev QM := widePullback (firstOrderInfinitesimals Mat) (fun _ : J ↦ D F) am
private abbrev mb := WidePullback.base am
private abbrev mp := WidePullback.π am
private abbrev cm : D P ≅ QM := diskWidePullbackIso compatibleMat carrierLimitMat

private theorem matrixBase (z : D P) : ι Mat (mb (cm.hom z)) = scalarArrow (b (ι P z)) := by
  have he := (diskWidePullbackIso_hom_base_assoc compatibleMat carrierLimitMat (ι Mat)).trans
    (map_ι bm)
  exact congrArg (fun k : D P ⟶ Mat ↦ k z) he

private theorem matrixFactor (j : J) (z : D P) : ι F (mp j (cm.hom z)) = p j (ι P z) := by
  have he := (diskWidePullbackIso_hom_π_assoc compatibleMat carrierLimitMat j (ι F)).trans
    (map_ι (p j))
  exact congrArg (fun k : D P ⟶ F ↦ k z) he

example : ((ι Mat (mb ((multiply P ≫ cm.hom) input))) 0 0).snd = 2 := by
  change ((ι Mat (mb (cm.hom (multiply P input)))) 0 0).snd = 2
  simp only [matrixBase, input, multiply_read, point_read]
  simp [scalarArrow, scalarRing, Matrix.scalar_apply]
  decide

private theorem matrixProductBase (u v : QM) :
    ι Mat (mb (diskWidePullbackMultiplyAt fm 1 ((u, v) : QM ⊗ QM))) =
      fm 1 (ι F (mp 1 u) * ι F (mp 1 v)) := by
  have he : diskWidePullbackMultiplyAt fm 1 ≫ mb ≫ ι Mat =
      (mp 1 ⊗ₘ mp 1) ≫ multiply F ≫ ι F ≫ fm 1 := by
    simp only [diskWidePullbackMultiplyAt, WidePullback.lift_base_assoc, Category.assoc, map_ι]
  exact (congrArg (fun k : QM ⊗ QM ⟶ Mat ↦ k (u, v)) he).trans
    (congrArg (fun t : F ↦ fm 1 t) (multiply_read (mp 1 u) (mp 1 v)))

example : ((ι Mat (mb (((cm.hom ⊗ₘ cm.hom) ≫ diskWidePullbackMultiplyAt fm 1) input)))
    0 0).snd = 2 := by
  let u := cm.hom (point x x_sq PUnit.unit)
  let v := cm.hom (point y y_sq PUnit.unit)
  change ((ι Mat (mb (diskWidePullbackMultiplyAt fm 1 (u, v)))) 0 0).snd = 2
  simp only [matrixProductBase, u, v, matrixFactor, point_read]
  change (scalarArrow (f 1 (p 1 x * p 1 y)) 0 0).snd = 2
  simp [scalarArrow, scalarRing, Matrix.scalar_apply]
  decide

end MatrixTarget

section EmptyFamily

private abbrev ef (_ : Fin 0) : F ⟶ B := internal (RingHom.fst B (B × B))
private def ep (j : Fin 0) : B ⟶ F := Fin.elim0 j
private instance (j : Fin 0) : IsRingHom (ep j) := Fin.elim0 j
private theorem eh (j : Fin 0) : ep j ≫ ef j = 𝟙 B := Fin.elim0 j

private def emptyLimit : IsLimit (WidePullbackCone.mk (𝟙 B) ep eh) :=
  WidePullbackCone.IsLimit.mk _ (fun s ↦ s.base) (fun s ↦ Category.comp_id s.base)
    (fun _ j ↦ Fin.elim0 j) (fun _ m hm _ ↦ (Category.comp_id m).symm.trans hm)

private abbrev ea (j : Fin 0) := map (ef j)
private abbrev QE := widePullback (D B) (fun _ : Fin 0 ↦ D F) ea
private abbrev eb := WidePullback.base ea
private abbrev ce : D B ≅ QE := diskWidePullbackIso eh emptyLimit

private def basePoint (a : B) (ha : a * a = 0) : T ⟶ D B :=
  lift (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ fun _ ↦ ha)

private theorem basePoint_read (a : B) (ha : a * a = 0) : ι B (basePoint a ha PUnit.unit) = a :=
  congrArg (fun k : T ⟶ B ↦ k PUnit.unit) (lift_ι _ _)

private def emptyInput : D B ⊗ D B :=
  (basePoint 2 two_sq PUnit.unit, basePoint ε DualNumber.eps_mul_eps PUnit.unit)

private theorem emptyBase (z : D B) : ι B (eb (ce.hom z)) = ι B z := by
  have he := diskWidePullbackIso_hom_base_assoc eh emptyLimit (ι B)
  rw [map_id, Category.id_comp] at he
  exact congrArg (fun k : D B ⟶ B ↦ k z) he

example : (ι B (eb ((multiply B ≫ ce.hom) emptyInput))).snd = 2 := by
  change (ι B (eb (ce.hom (multiply B emptyInput)))).snd = 2
  simp only [emptyBase, emptyInput, multiply_read, basePoint_read]
  decide

private theorem emptyProductBase (u v : QE) :
    eb (diskWidePullbackMultiply ef ((u, v) : QE ⊗ QE)) = multiply B (eb u, eb v) := by
  have he : diskWidePullbackMultiply ef ≫ eb = (eb ⊗ₘ eb) ≫ multiply B := by
    rw [diskWidePullbackMultiply, WidePullback.lift_base]
  exact congrArg (fun k : QE ⊗ QE ⟶ D B ↦ k (u, v)) he

example : (ι B (eb (((ce.hom ⊗ₘ ce.hom) ≫ diskWidePullbackMultiply ef) emptyInput))).snd = 2 := by
  let u := ce.hom (basePoint 2 two_sq PUnit.unit)
  let v := ce.hom (basePoint ε DualNumber.eps_mul_eps PUnit.unit)
  change (ι B (eb (diskWidePullbackMultiply ef (u, v)))).snd = 2
  simp only [emptyProductBase, multiply_read, u, v, emptyBase, basePoint_read]
  decide

end EmptyFamily

end SquareZeroWidePullbackMultiplicationTest
