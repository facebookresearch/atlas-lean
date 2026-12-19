/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Abel

/-!
# A sequential tower whose transition images are a fixed coaugmentation

Let a monic natural transformation from a constant object into a
sequential tower be given. If every bonding map vanishes after the
preceding cokernel projection, native mono-lifting factors it through
that coaugmentation. The factor is a retraction at the next stage.

Finite prefix sums then give a section of the original Roos difference,
and the same factors prove that the original coaugmentation cone is
limiting. This is the finite condition needed for a CE prefix model;
no limit Iso, lim-one vanishing, boundedness, or weak convergence is
assumed. Exactness of countable products is not needed for this lemma.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
    {A : C} {T : ℕᵒᵖ ⥤ C}
    (α : (Functor.const ℕᵒᵖ).obj A ⟶ T)
    (hMono : ∀ n : ℕ, Mono (α.app (op n)))
    (hZero : ∀ n : ℕ, T.map (homOfLE (Nat.le_succ n)).op ≫
      cokernel.π (α.app (op n)) = 0)

/-- The actual preceding-image factor of a bonding map. -/
def constantImageFactor (n : ℕ) : T.obj (op (n + 1)) ⟶ A := by
  letI : Mono (α.app (op n)) := hMono n
  exact Abelian.monoLift (α.app (op n))
    (T.map (homOfLE (Nat.le_succ n)).op) (hZero n)

/-- The factor has the original bonding-map characteristic. -/
@[reassoc]
theorem constantImageFactor_comp (n : ℕ) :
    constantImageFactor α hMono hZero n ≫ α.app (op n) =
      T.map (homOfLE (Nat.le_succ n)).op := by
  letI : Mono (α.app (op n)) := hMono n
  exact Abelian.monoLift_comp _ _ _

/-- The next coaugmentation is split by that same factor. -/
@[reassoc]
theorem app_comp_constantImageFactor (n : ℕ) :
    α.app (op (n + 1)) ≫ constantImageFactor α hMono hZero n = 𝟙 A := by
  letI : Mono (α.app (op n)) := hMono n
  have hα : α.app (op (n + 1)) ≫ T.map (homOfLE (Nat.le_succ n)).op =
      α.app (op n) := by
    simpa only [Functor.const_obj_map, Category.id_comp] using
      (α.naturality (homOfLE (Nat.le_succ n)).op).symm
  apply (cancel_mono (α.app (op n))).1
  rw [Category.assoc, constantImageFactor_comp]
  simpa only [Category.id_comp] using hα

/-- A finite prefix correction on the original product. -/
def constantImageCorrection (n : ℕ) : sequentialProduct T ⟶ A :=
  ∑ k ∈ Finset.range n,
    Pi.π (fun k : ℕ => T.obj (op k)) (k + 1) ≫ constantImageFactor α hMono hZero k

theorem constantImageCorrection_succ (n : ℕ) :
    constantImageCorrection α hMono hZero (n + 1) =
      constantImageCorrection α hMono hZero n +
        Pi.π (fun k : ℕ => T.obj (op k)) (n + 1) ≫ constantImageFactor α hMono hZero n := by
  exact Finset.sum_range_succ _ n

/-- Finite corrections define a section of the original Roos difference. -/
def constantImageDifferenceSection : sequentialProduct T ⟶ sequentialProduct T :=
  Pi.lift (fun n => Pi.π (fun k : ℕ => T.obj (op k)) n -
    constantImageCorrection α hMono hZero n ≫ α.app (op n))

@[reassoc]
theorem constantImageDifferenceSection_π (n : ℕ) :
    constantImageDifferenceSection α hMono hZero ≫ Pi.π (fun k : ℕ => T.obj (op k)) n =
      Pi.π (fun k : ℕ => T.obj (op k)) n -
        constantImageCorrection α hMono hZero n ≫ α.app (op n) := by
  exact Pi.lift_comp_π _ n

/-- Every original product row is solved by this finite-sum section. -/
theorem constantImageDifferenceSection_comp_difference :
    constantImageDifferenceSection α hMono hZero ≫ sequentialDifference T = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  simp only [Category.id_comp]
  have hα : α.app (op (n + 1)) ≫ T.map (homOfLE (Nat.le_succ n)).op =
      α.app (op n) := by
    simpa only [Functor.const_obj_map, Category.id_comp] using
      (α.naturality (homOfLE (Nat.le_succ n)).op).symm
  calc
    _ = constantImageDifferenceSection α hMono hZero ≫
        (Pi.π (fun k : ℕ => T.obj (op k)) n -
          Pi.π (fun k : ℕ => T.obj (op k)) (n + 1) ≫
            T.map (homOfLE (Nat.le_succ n)).op) := by
      rw [Category.assoc, sequentialDifference_π]
    _ = (Pi.π (fun k : ℕ => T.obj (op k)) n -
          constantImageCorrection α hMono hZero n ≫ α.app (op n)) -
        (Pi.π (fun k : ℕ => T.obj (op k)) (n + 1) -
          constantImageCorrection α hMono hZero (n + 1) ≫ α.app (op (n + 1))) ≫
            T.map (homOfLE (Nat.le_succ n)).op := by
      simp only [Preadditive.comp_sub, ← Category.assoc, constantImageDifferenceSection_π]
    _ = Pi.π (fun k : ℕ => T.obj (op k)) n := by
      simp only [Preadditive.sub_comp, Category.assoc, hα]
      rw [constantImageCorrection_succ]
      simp only [Preadditive.add_comp, Category.assoc, constantImageFactor_comp]
      abel

/-- The actual lim-one object is zero; no vanishing premise is supplied. -/
theorem isZero_sequentialLimOne_of_constantImage : IsZero (sequentialLimOne T) := by
  letI : IsSplitEpi (sequentialDifference T) :=
    ⟨constantImageDifferenceSection α hMono hZero,
      constantImageDifferenceSection_comp_difference α hMono hZero⟩
  exact isZero_sequentialLimOne_of_epi T

/-- The original constant coaugmentation cone is a native limit cone. -/
def isLimit_of_constantImage : IsLimit (Cone.mk A α) where
  lift s := s.π.app (op 1) ≫ constantImageFactor α hMono hZero 0
  fac s := by
    have hconst : ∀ n : ℕ,
        s.π.app (op (n + 1)) ≫ constantImageFactor α hMono hZero n =
          s.π.app (op 1) ≫ constantImageFactor α hMono hZero 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
          have hstep :
              s.π.app (op (n + 1)) ≫ constantImageFactor α hMono hZero n =
                s.π.app (op (n + 2)) ≫ constantImageFactor α hMono hZero (n + 1) := by
            calc
              _ = (s.π.app (op (n + 2)) ≫
                  T.map (homOfLE (Nat.le_succ (n + 1))).op) ≫
                    constantImageFactor α hMono hZero n := by
                rw [s.w]
              _ = s.π.app (op (n + 2)) ≫ constantImageFactor α hMono hZero (n + 1) ≫
                  α.app (op (n + 1)) ≫ constantImageFactor α hMono hZero n := by
                rw [← constantImageFactor_comp]
                simp only [Category.assoc]
              _ = _ := by
                simp only [app_comp_constantImageFactor, Category.comp_id]
          exact hstep.symm.trans ih
    rintro ⟨n⟩
    calc
      _ = (s.π.app (op (n + 1)) ≫ constantImageFactor α hMono hZero n) ≫
          α.app (op n) := by rw [hconst]
      _ = s.π.app (op (n + 1)) ≫ T.map (homOfLE (Nat.le_succ n)).op := by
        rw [Category.assoc, constantImageFactor_comp]
      _ = s.π.app (op n) := s.w _
  uniq s m hm := by
    calc
      m = m ≫ (α.app (op 1) ≫ constantImageFactor α hMono hZero 0) := by
        rw [app_comp_constantImageFactor, Category.comp_id]
      _ = (m ≫ α.app (op 1)) ≫ constantImageFactor α hMono hZero 0 :=
        (Category.assoc _ _ _).symm
      _ = _ := by rw [hm (op 1)]

end CategoryTheory.Limits
