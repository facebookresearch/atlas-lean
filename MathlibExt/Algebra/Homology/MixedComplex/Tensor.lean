/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.MixedComplex.OfBoundaryHomotopy
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Tactic.Abel

/-!
# Tensor products of mixed complexes

The underlying complex is the native tensor product of chain complexes.
On the summand of bidegree `(p,q)`, the mixed operator is
`B_M(p) ⊗ 1 + (-1)^p (1 ⊗ B_N(q))`.

The native tensor homotopies give anticommutation with the differential,
including its degree-zero edge. Square-zero is proved on the actual
coproduct summands: the two cross terms cancel in every characteristic.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Category CategoryTheory.Preadditive HomologicalComplex

namespace MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasZeroObject C] [(curriedTensor C).Additive]
  [∀ X : C, ((curriedTensor C).obj X).Additive]

/-- The native integral Koszul sign, acting on every preadditive hom group. -/
def tensorSign (p : ℕ) : ℤˣ := (-1 : ℤˣ) ^ p

@[simp] theorem tensorSign_zero : tensorSign 0 = 1 := rfl

theorem tensorSign_succ (p : ℕ) : tensorSign (p + 1) = -tensorSign p := by
  apply Units.ext
  simp [tensorSign, pow_succ]

@[simp] theorem tensorSign_mul_self (p : ℕ) : tensorSign p * tensorSign p = 1 :=
  Int.units_mul_self (tensorSign p)

section TensorMapsZero

variable (K L : ChainComplex C ℕ) [HomologicalComplex.HasTensor K L]

theorem nativeTensorHom_zero_left :
    HomologicalComplex.tensorHom (0 : K ⟶ K) (𝟙 L) = 0 := by
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp [HomologicalComplex.tensorHom, HomologicalComplex.ι_mapBifunctorMap]

theorem nativeTensorHom_zero_right :
    HomologicalComplex.tensorHom (𝟙 K) (0 : L ⟶ L) = 0 := by
  ext n
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp [HomologicalComplex.tensorHom, HomologicalComplex.ι_mapBifunctorMap]

end TensorMapsZero

variable (M N : MixedComplex C)
  [HomologicalComplex.HasTensor M.underlying N.underlying]

/-- The mixed operator on the native tensor degree object. -/
def tensorB (n : ℕ) :
    (HomologicalComplex.tensorObj M.underlying N.underlying).X n ⟶
      (HomologicalComplex.tensorObj M.underlying N.underlying).X (n + 1) :=
  HomologicalComplex.mapBifunctorDesc
    (fun p q h =>
      (M.B p ▷ N.underlying.X q) ≫
          HomologicalComplex.ιTensorObj M.underlying N.underlying
            (p + 1) q (n + 1) (by have hpq : p + q = n := h; omega) +
        tensorSign p • ((M.underlying.X p ◁ N.B q) ≫
          HomologicalComplex.ιTensorObj M.underlying N.underlying
            p (q + 1) (n + 1) (by have hpq : p + q = n := h; omega)))

/-- Characterization on every original tensor summand, with no chosen
presentation or mixed-law hypothesis. -/
@[reassoc]
theorem ι_tensorB (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj M.underlying N.underlying p q n h ≫ tensorB M N n =
      (M.B p ▷ N.underlying.X q) ≫
          HomologicalComplex.ιTensorObj M.underlying N.underlying
            (p + 1) q (n + 1) (by omega) +
        tensorSign p • ((M.underlying.X p ◁ N.B q) ≫
          HomologicalComplex.ιTensorObj M.underlying N.underlying
            p (q + 1) (n + 1) (by omega)) := by
  apply HomologicalComplex.ι_mapBifunctorDesc

/-- The native tensoring of the two original boundary homotopies. Its
components are the sum of the native left and signed right operators. -/
def tensorBoundaryHomotopy :
    Homotopy
      (0 : HomologicalComplex.tensorObj M.underlying N.underlying ⟶
        HomologicalComplex.tensorObj M.underlying N.underlying) 0 := by
  let h₁ := HomologicalComplex.mapBifunctorMapHomotopy₁
    M.boundaryHomotopy (𝟙 N.underlying) (curriedTensor C) (ComplexShape.down ℕ)
  let h₂ := HomologicalComplex.mapBifunctorMapHomotopy₂
    (𝟙 M.underlying) N.boundaryHomotopy (curriedTensor C) (ComplexShape.down ℕ)
  let h := h₁.add h₂
  exact
    { hom := h.hom
      zero := h.zero
      comm n := by
        have hn := h.comm n
        simpa only [nativeTensorHom_zero_left, nativeTensorHom_zero_right,
          zero_add, HomologicalComplex.zero_f_apply] using hn }

/-- The tensor operator is exactly the relevant component of the native
sum homotopy. The sign comes from `ComplexShape.ε_down_ℕ`. -/
theorem tensorB_eq_boundaryHomotopy_hom (n : ℕ) :
    tensorB M N n = (tensorBoundaryHomotopy M N).hom n (n + 1) := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  have h₁ := HomologicalComplex.mapBifunctorMapHomotopy.ιMapBifunctor_hom₁
    M.boundaryHomotopy (𝟙 N.underlying) (curriedTensor C) (ComplexShape.down ℕ)
    (p + 1) p q n (n + 1) h
      ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl))
  have h₂ := HomologicalComplex.mapBifunctorMapHomotopy.ιMapBifunctor_hom₂
    (𝟙 M.underlying) N.boundaryHomotopy (curriedTensor C) (ComplexShape.down ℕ)
    p (q + 1) q n (n + 1) h
      ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel (q + 1) q from rfl))
  rw [ι_tensorB]
  dsimp only [tensorBoundaryHomotopy, Homotopy.add]
  rw [comp_add]
  congr 1
  · simpa [HomologicalComplex.ιMapBifunctorOrZero,
      HomologicalComplex.ιTensorObj, tensorSign, boundaryHomotopy_hom] using h₁.symm
  · simpa [HomologicalComplex.ιMapBifunctorOrZero,
      HomologicalComplex.ιTensorObj, tensorSign, boundaryHomotopy_hom,
      Linear.units_smul_comp] using h₂.symm

/-- The pure left composite is zero on every original summand. -/
theorem tensorB_left_square (p q n : ℕ) (h : p + q + 2 = n) :
    (M.B p ▷ N.underlying.X q) ≫ (M.B (p + 1) ▷ N.underlying.X q) ≫
      HomologicalComplex.ιTensorObj M.underlying N.underlying (p + 2) q n (by omega) = 0 := by
  rw [← comp_whiskerRight_assoc, M.B_comp_B, zero_whiskerRight, zero_comp]

/-- The pure right composite is zero on every original summand. -/
theorem tensorB_right_square (p q n : ℕ) (h : p + q + 2 = n) :
    (M.underlying.X p ◁ N.B q) ≫ (M.underlying.X p ◁ N.B (q + 1)) ≫
      HomologicalComplex.ιTensorObj M.underlying N.underlying p (q + 2) n (by omega) = 0 := by
  rw [← whiskerLeft_comp_assoc, N.B_comp_B, whiskerLeft_zero, zero_comp]

/-- The two cross composites have the same underlying tensor morphism.
Their coefficients in the square are opposite integral units. -/
theorem tensorB_cross (p q n : ℕ) (h : p + q + 2 = n) :
    (M.B p ▷ N.underlying.X q) ≫ (M.underlying.X (p + 1) ◁ N.B q) ≫
        HomologicalComplex.ιTensorObj M.underlying N.underlying (p + 1) (q + 1) n (by omega) =
      (M.underlying.X p ◁ N.B q) ≫ (M.B p ▷ N.underlying.X (q + 1)) ≫
        HomologicalComplex.ιTensorObj M.underlying N.underlying (p + 1) (q + 1) n (by omega) := by
  rw [whisker_exchange_assoc]

/-- Square-zero of the actual tensor mixed operator, proved from the two
original square-zero operators and the Koszul cross-term cancellation. -/
theorem tensorB_comp_tensorB (n : ℕ) :
    tensorB M N n ≫ tensorB M N (n + 1) = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  have hsum : p + q + 2 = n + 2 := by omega
  have hl := tensorB_left_square M N p q (n + 2) hsum
  have hr := tensorB_right_square M N p q (n + 2) hsum
  have hc := tensorB_cross M N p q (n + 2) hsum
  calc
    HomologicalComplex.ιTensorObj M.underlying N.underlying p q n h ≫
        (tensorB M N n ≫ tensorB M N (n + 1)) =
      (M.B p ▷ N.underlying.X q) ≫ (M.B (p + 1) ▷ N.underlying.X q) ≫
          HomologicalComplex.ιTensorObj M.underlying N.underlying
            (p + 2) q (n + 2) (by omega) +
        tensorSign (p + 1) • ((M.B p ▷ N.underlying.X q) ≫
          (M.underlying.X (p + 1) ◁ N.B q) ≫
            HomologicalComplex.ιTensorObj M.underlying N.underlying
              (p + 1) (q + 1) (n + 2) (by omega)) +
        tensorSign p • ((M.underlying.X p ◁ N.B q) ≫
          (M.B p ▷ N.underlying.X (q + 1)) ≫
            HomologicalComplex.ιTensorObj M.underlying N.underlying
              (p + 1) (q + 1) (n + 2) (by omega)) +
        (tensorSign p * tensorSign p) • ((M.underlying.X p ◁ N.B q) ≫
          (M.underlying.X p ◁ N.B (q + 1)) ≫
            HomologicalComplex.ιTensorObj M.underlying N.underlying
              p (q + 2) (n + 2) (by omega)) := by
        rw [← assoc, ι_tensorB]
        simp only [add_comp, Linear.units_smul_comp, assoc, ι_tensorB,
          comp_add, Linear.comp_units_smul, smul_add, smul_smul]
        abel
    _ = 0 := by
      rw [hl, hr, tensorSign_succ, hc]
      simp only [smul_zero, Units.neg_smul, zero_add, add_zero, neg_add_cancel]
    _ = HomologicalComplex.ιTensorObj M.underlying N.underlying p q n h ≫ 0 := by simp

/-- The canonical native tensor boundary homotopy is square-zero; this is
an earned theorem, rather than data accepted from a caller. -/
theorem tensorBoundaryHomotopy_square (n : ℕ) :
    (tensorBoundaryHomotopy M N).hom n (n + 1) ≫
      (tensorBoundaryHomotopy M N).hom (n + 1) (n + 2) = 0 := by
  simpa only [← tensorB_eq_boundaryHomotopy_hom] using tensorB_comp_tensorB M N n

/-- Tensor product on the existing native mixed-complex type. -/
def tensorObj : MixedComplex C :=
  ofBoundaryHomotopy (HomologicalComplex.tensorObj M.underlying N.underlying)
    (tensorBoundaryHomotopy M N) (tensorBoundaryHomotopy_square M N)

@[simp] theorem tensorObj_underlying :
    (tensorObj M N).underlying = HomologicalComplex.tensorObj M.underlying N.underlying := rfl

@[simp] theorem tensorObj_B (n : ℕ) : (tensorObj M N).B n = tensorB M N n :=
  (tensorB_eq_boundaryHomotopy_hom M N n).symm

/-- The actual mixed tensor's summand equation. -/
@[reassoc]
theorem tensorObj_B_ι (p q n : ℕ) (h : p + q = n) :
    HomologicalComplex.ιTensorObj M.underlying N.underlying p q n h ≫ (tensorObj M N).B n =
      (M.B p ▷ N.underlying.X q) ≫
          HomologicalComplex.ιTensorObj M.underlying N.underlying
            (p + 1) q (n + 1) (by omega) +
        tensorSign p • ((M.underlying.X p ◁ N.B q) ≫
          HomologicalComplex.ιTensorObj M.underlying N.underlying
            p (q + 1) (n + 1) (by omega)) := by
  simpa only [tensorObj_B] using ι_tensorB M N p q n h

/-- The degree-zero mixed boundary equation, earned by the native tensor
homotopy construction. -/
theorem tensorObj_B_zero_comp_d :
    (tensorObj M N).B 0 ≫ (tensorObj M N).underlying.d 1 0 = 0 :=
  (tensorObj M N).B_b_zero

/-- Anticommutation with the native tensor differential in every positive
degree, without an abelian or coefficient-ring hypothesis. -/
theorem tensorObj_B_comp_d_add_d_comp_B (n : ℕ) :
    (tensorObj M N).B (n + 1) ≫ (tensorObj M N).underlying.d (n + 2) (n + 1) +
      (tensorObj M N).underlying.d (n + 1) n ≫ (tensorObj M N).B n = 0 :=
  (tensorObj M N).anticomm n

end MixedComplex
