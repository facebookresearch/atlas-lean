/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroFiniteAdditionMul
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.RingTheory.DualNumber

/-!
Over three iterated integer dual-number extensions, the disk coordinates `ε` and `η`
have a sum with nonzero square. Multiplication of both coordinates by the third generator
`ζ` admits the tuple, with sum `ζε + ζη`. For the admitted tuple `(ε, 2ε)` the two
addition and multiplication paths both retain the coefficient `3` of `ζε`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory firstOrderInfinitesimals
open CartesianMonoidalCategory (toUnit)
open scoped RingObj CommRingObj AddMonObj

namespace SquareZeroFiniteAdditionMulTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := DualNumber ℤ
private abbrev B := DualNumber A
private abbrev R := DualNumber B
private abbrev D := firstOrderInfinitesimals R
private abbrev T := 𝟙_ Type
private abbrev c : Fan (fun _ : Fin 2 ↦ D) := (Types.productLimitCone (fun _ : Fin 2 ↦ D)).cone
private abbrev hc := (Types.productLimitCone (fun _ : Fin 2 ↦ D)).isLimit
private abbrev U := finiteAdditionDomain R c

private def epsilon (n : ℤ) : R :=
  TrivSqZeroExt.inl (TrivSqZeroExt.inl (TrivSqZeroExt.inr n : A) : B)
private def eta : R := TrivSqZeroExt.inl (TrivSqZeroExt.inr 1 : B)
private def zeta : R := TrivSqZeroExt.inr 1

private theorem epsilon_sq (n : ℤ) : epsilon n * epsilon n = 0 := by
  let a : A := TrivSqZeroExt.inr n
  let b : B := TrivSqZeroExt.inl a
  have ha : a * a = 0 := TrivSqZeroExt.inr_mul_inr ℤ n n
  have hb : b * b = 0 := (TrivSqZeroExt.inl_mul_inl A a a).trans
    ((congrArg (TrivSqZeroExt.inl : A → B) ha).trans (TrivSqZeroExt.inl_zero A))
  exact (TrivSqZeroExt.inl_mul_inl B b b).trans
    ((congrArg (TrivSqZeroExt.inl : B → R) hb).trans (TrivSqZeroExt.inl_zero B))

private theorem eta_sq : eta * eta = 0 :=
  (TrivSqZeroExt.inl_mul_inl B (TrivSqZeroExt.inr 1 : B) (TrivSqZeroExt.inr 1 : B)).trans
    ((congrArg (TrivSqZeroExt.inl : B → R) (TrivSqZeroExt.inr_mul_inr A 1 1)).trans
      (TrivSqZeroExt.inl_zero B))

private def disk (a : R) (ha : a * a = 0) : D :=
  lift (T := T) (↾fun _ ↦ a) (ConcreteCategory.hom_ext _ _ fun _ ↦ ha) PUnit.unit

private theorem disk_read (a : R) (ha : a * a = 0) : ι R (disk a ha) = a := by
  let f : T ⟶ R := ↾fun _ ↦ a
  have h : f * f = 0 := ConcreteCategory.hom_ext _ _ fun _ ↦ ha
  exact congrArg (fun k : T ⟶ R ↦ k PUnit.unit) (lift_ι f h)

private abbrev coeff := disk zeta (TrivSqZeroExt.inr_mul_inr B _ _)
private abbrev e (n : ℤ) := disk (epsilon n) (epsilon_sq n)
private abbrev h := disk eta eta_sq
private def excluded : c.pt := ![e 1, h]
private def allowed : c.pt := ![e 1, e 2]

private theorem sum_read (u : c.pt) : finiteCarrierSum R c u = ι R (u 0) + ι R (u 1) := by
  unfold finiteCarrierSum
  rw [Fin.sum_univ_two]
  rfl

private theorem excluded_read : finiteCarrierSum R c excluded = epsilon 1 + eta := by
  rw [sum_read]
  exact congrArg₂ (· + ·) (disk_read (epsilon 1) (epsilon_sq 1)) (disk_read eta eta_sq)

private theorem excluded_square :
    ((finiteCarrierSum R c excluded) * (finiteCarrierSum R c excluded)).fst.snd.snd = 2 := by
  rw [excluded_read]
  rfl

example : ¬ ∃ u : U, finiteAdditionInput R c u = excluded := by
  rintro ⟨u, hu⟩
  have hv := congrArg (fun k : U ⟶ R ↦ k u) (finiteAddition_ι R c)
  change ι R (finiteAddition R c u) = finiteCarrierSum R c (finiteAdditionInput R c u) at hv
  rw [hu] at hv
  have hs := congrArg (fun k : D ⟶ R ↦ k (finiteAddition R c u)) (ι_mul_ι R)
  change ι R (finiteAddition R c u) * ι R (finiteAddition R c u) = 0 at hs
  rw [hv] at hs
  exact (by decide : (2 : ℤ) ≠ 0)
    (excluded_square.symm.trans (congrArg (fun z : R ↦ z.fst.snd.snd) hs))

private theorem prod_read (x y : D) : ι R (multiply R (x, y)) = ι R x * ι R y :=
  congrArg (fun k : D ⊗ D ⟶ R ↦ k (x, y)) (multiply_ι R)

-- Compute with the actual fan lift, not the new tuple projection formula.
private theorem tuple_read (u : c.pt) (i : Fin 2) :
    ι R (fixedDiskMulTuple R c hc (coeff, u) i) = zeta * ι R (u i) := by
  unfold fixedDiskMulTuple
  let legs : ∀ i : Fin 2, D ⊗ c.pt ⟶ D := fun i ↦
    CartesianMonoidalCategory.lift (CartesianMonoidalCategory.fst D c.pt)
      (CartesianMonoidalCategory.snd D c.pt ≫ c.proj i) ≫ multiply R
  have hproj := hc.fac (Fan.mk (D ⊗ c.pt) legs) ⟨i⟩
  have he := congrArg (fun k : D ⊗ c.pt ⟶ D ↦ k (coeff, u)) hproj
  change (hc.lift (Fan.mk (D ⊗ c.pt) legs) (coeff, u)) i = multiply R (coeff, u i) at he
  exact (congrArg (ι R) he).trans ((prod_read _ _).trans
    (congrArg (· * ι R (u i)) (disk_read zeta (TrivSqZeroExt.inr_mul_inr B 1 1))))

-- Compute the actual admission lift, then the original finite addition.
private theorem total_read (u : c.pt) :
    ι R (finiteAddition R c (fixedDiskMulAdmission R c hc (coeff, u))) =
      zeta * ι R (u 0) + zeta * ι R (u 1) := by
  have hi : fixedDiskMulAdmission R c hc ≫ finiteAdditionInput R c =
      fixedDiskMulTuple R c hc := by
    unfold fixedDiskMulAdmission finiteAdditionInput
    exact pullback.lift_fst _ _ _
  have hs := congrArg (fun k : U ⟶ R ↦ k (fixedDiskMulAdmission R c hc (coeff, u)))
    (finiteAddition_ι R c)
  have hp := congrArg (fun k : D ⊗ c.pt ⟶ c.pt ↦ k (coeff, u)) hi
  change ι R (finiteAddition R c (fixedDiskMulAdmission R c hc (coeff, u))) =
    finiteCarrierSum R c ((fixedDiskMulAdmission R c hc ≫ finiteAdditionInput R c) (coeff, u)) at hs
  exact hs.trans ((congrArg (finiteCarrierSum R c) hp).trans
    ((sum_read _).trans (congrArg₂ (· + ·) (tuple_read u 0) (tuple_read u 1))))

example : ι R (finiteAddition R c (fixedDiskMulAdmission R c hc (coeff, excluded))) =
    zeta * epsilon 1 + zeta * eta := by
  rw [total_read]
  exact congrArg₂ (fun a b ↦ zeta * a + zeta * b)
    (disk_read (epsilon 1) (epsilon_sq 1)) (disk_read eta eta_sq)

private theorem excluded_zero_read : ι R (excluded 0) = epsilon 1 :=
  disk_read (epsilon 1) (epsilon_sq 1)
private theorem excluded_one_read : ι R (excluded 1) = eta := disk_read eta eta_sq

example : ι R (finiteAddition R c (fixedDiskMulAdmission R c hc (coeff, excluded))) ≠ 0 := by
  intro he
  have hn := congrArg (fun z : R ↦ z.snd.fst.snd) he
  rw [total_read, excluded_zero_read, excluded_one_read] at hn
  exact (by decide : (1 : ℤ) ≠ 0) hn

private theorem allowed_sum : finiteCarrierSum R c allowed = epsilon 3 := by
  rw [sum_read]
  exact (congrArg₂ (· + ·) (disk_read (epsilon 1) (epsilon_sq 1))
    (disk_read (epsilon 2) (epsilon_sq 2))).trans rfl

private def allowedPoint : T ⟶ U :=
  (finiteAddition_isPullback R c).lift (↾fun _ ↦ allowed) (↾fun _ ↦ e 3) (by
    apply ConcreteCategory.hom_ext
    intro x
    exact allowed_sum.trans (disk_read (epsilon 3) (epsilon_sq 3)).symm)

private theorem allowed_input : finiteAdditionInput R c (allowedPoint PUnit.unit) = allowed :=
  congrArg (fun k : T ⟶ c.pt ↦ k PUnit.unit) ((finiteAddition_isPullback R c).lift_fst _ _ _)

example :
    (ι R (((𝟙 D ⊗ₘ finiteAdditionInput R c) ≫ fixedDiskMulAdmission R c hc ≫
      finiteAddition R c) (coeff, allowedPoint PUnit.unit))).snd.fst.snd = 3 := by
  change (ι R (finiteAddition R c (fixedDiskMulAdmission R c hc
    (coeff, finiteAdditionInput R c (allowedPoint PUnit.unit))))).snd.fst.snd = 3
  rw [allowed_input, total_read]
  have h₀ : ι R (allowed 0) = epsilon 1 := disk_read (epsilon 1) (epsilon_sq 1)
  have h₁ : ι R (allowed 1) = epsilon 2 := disk_read (epsilon 2) (epsilon_sq 2)
  rw [h₀, h₁]
  rfl

example : (ι R (((𝟙 D ⊗ₘ finiteAddition R c) ≫ multiply R)
    (coeff, allowedPoint PUnit.unit))).snd.fst.snd = 3 := by
  change (ι R (multiply R (coeff, finiteAddition R c (allowedPoint PUnit.unit)))).snd.fst.snd = 3
  rw [prod_read, disk_read zeta (TrivSqZeroExt.inr_mul_inr B 1 1)]
  have hs := congrArg (fun k : U ⟶ R ↦ k (allowedPoint PUnit.unit)) (finiteAddition_ι R c)
  change ι R (finiteAddition R c (allowedPoint PUnit.unit)) =
    finiteCarrierSum R c (finiteAdditionInput R c (allowedPoint PUnit.unit)) at hs
  rw [hs, allowed_input, allowed_sum]
  rfl

end SquareZeroFiniteAdditionMulTest
