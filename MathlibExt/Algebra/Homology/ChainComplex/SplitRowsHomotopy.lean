/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitRowLifting
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexKernels

/-!
# Compatible homotopies with split horizontal rows

Consider nonnegative chain complexes of complexes of an arbitrary inner shape.
Each source row has a generalized-inverse splitting and projective terms.
Homology projectivity follows from the strict degreewise retract. The target's actual augmented and successor maps into
kernels are assumed epic on every inner term and cycle object.

A map with zero augmentation then has a homotopy whose components are whole
inner chain maps. Relative row lifting constructs the successive comparison
defects, and native inductive homotopy construction assembles them. No bound on
the inner index type and no projectivity in the category of complexes is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uI

namespace ChainComplex.SplitRows

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I}

/-- The target's first differential, factored through its actual augmentation
kernel in the category of inner complexes. -/
def augmentationKernelMap (Q : ChainComplex (HomologicalComplex C c) ℕ)
    {B : HomologicalComplex C c} (b : Q.X 0 ⟶ B)
    (hb : Q.d 1 0 ≫ b = 0) : Q.X 1 ⟶ kernel b :=
  kernel.lift b (Q.d 1 0) hb

/-- The first kernel map followed by its native inclusion is the actual first
differential of the target. -/
@[reassoc (attr := simp)]
theorem augmentationKernelMap_ι (Q : ChainComplex (HomologicalComplex C c) ℕ)
    {B : HomologicalComplex C c} (b : Q.X 0 ⟶ B) (hb : Q.d 1 0 ≫ b = 0) :
    augmentationKernelMap Q b hb ≫ kernel.ι b = Q.d 1 0 :=
  kernel.lift_ι _ _ _

/-- A successor differential, factored through the actual preceding
differential kernel in the category of inner complexes. -/
def differentialKernelMap (Q : ChainComplex (HomologicalComplex C c) ℕ) (n : ℕ) :
    Q.X (n + 2) ⟶ kernel (Q.d (n + 1) n) :=
  kernel.lift (Q.d (n + 1) n) (Q.d (n + 2) (n + 1)) (Q.d_comp_d _ _ _)

/-- Each successor kernel map followed by its native inclusion is the actual
successor differential of the target. -/
@[reassoc (attr := simp)]
theorem differentialKernelMap_ι (Q : ChainComplex (HomologicalComplex C c) ℕ) (n : ℕ) :
    differentialKernelMap Q n ≫ kernel.ι (Q.d (n + 1) n) = Q.d (n + 2) (n + 1) :=
  kernel.lift_ι _ _ _

variable (P Q : ChainComplex (HomologicalComplex C c) ℕ)
  (s : ∀ n : ℕ, HomologicalComplex.Splitting (P.X n))
  [∀ n : ℕ, ∀ i : I, Projective ((P.X n).X i)]
  {B : HomologicalComplex C c} (b : Q.X 0 ⟶ B) (hb : Q.d 1 0 ≫ b = 0)
  [∀ i : I, Epi ((augmentationKernelMap Q b hb).f i)]
  [∀ i : I, Epi (cyclesMap (augmentationKernelMap Q b hb) i)]
  [∀ n : ℕ, ∀ i : I, Epi ((differentialKernelMap Q n).f i)]
  [∀ n : ℕ, ∀ i : I, Epi (cyclesMap (differentialKernelMap Q n) i)]

private def liftFirstRow (e : P ⟶ Q) (he : e.f 0 ≫ b = 0) : P.X 0 ⟶ Q.X 1 := by
  letI : ∀ i : I, Projective ((P.X 0).X i) := fun i => inferInstance
  exact (s 0).liftMap (augmentationKernelMap Q b hb) (kernel.lift b (e.f 0) he)

private theorem liftFirstRow_comp (e : P ⟶ Q) (he : e.f 0 ≫ b = 0) :
    liftFirstRow P Q s b hb e he ≫ Q.d 1 0 = e.f 0 := by
  letI : ∀ i : I, Projective ((P.X 0).X i) := fun i => inferInstance
  change (s 0).liftMap (augmentationKernelMap Q b hb) (kernel.lift b (e.f 0) he) ≫
    Q.d 1 0 = e.f 0
  rw [← augmentationKernelMap_ι Q b hb, ← Category.assoc, (s 0).liftMap_comp,
    kernel.lift_ι]

private def liftHigherRow (n : ℕ) (a : P.X (n + 1) ⟶ Q.X (n + 1))
    (ha : a ≫ Q.d (n + 1) n = 0) : P.X (n + 1) ⟶ Q.X (n + 2) := by
  letI : ∀ i : I, Projective ((P.X (n + 1)).X i) := fun i => inferInstance
  exact (s (n + 1)).liftMap (differentialKernelMap Q n)
    (kernel.lift (Q.d (n + 1) n) a ha)

private theorem liftHigherRow_comp (n : ℕ) (a : P.X (n + 1) ⟶ Q.X (n + 1))
    (ha : a ≫ Q.d (n + 1) n = 0) :
    liftHigherRow P Q s n a ha ≫ Q.d (n + 2) (n + 1) = a := by
  letI : ∀ i : I, Projective ((P.X (n + 1)).X i) := fun i => inferInstance
  change (s (n + 1)).liftMap (differentialKernelMap Q n)
      (kernel.lift (Q.d (n + 1) n) a ha) ≫ Q.d (n + 2) (n + 1) = a
  rw [← differentialKernelMap_ι Q n, ← Category.assoc, (s (n + 1)).liftMap_comp,
    kernel.lift_ι]

variable (e : P ⟶ Q) (he : e.f 0 ≫ b = 0)

private def firstComparisonDefect : P.X 1 ⟶ Q.X 1 :=
  e.f 1 - P.d 1 0 ≫ liftFirstRow P Q s b hb e he

private theorem firstComparisonDefect_d :
    firstComparisonDefect P Q s b hb e he ≫ Q.d 1 0 = 0 := by
  rw [firstComparisonDefect, Preadditive.sub_comp, Category.assoc,
    liftFirstRow_comp, e.comm 1 0, sub_self]

private def liftSecondRow : P.X 1 ⟶ Q.X 2 :=
  liftHigherRow P Q s 0 (firstComparisonDefect P Q s b hb e he)
    (firstComparisonDefect_d P Q s b hb e he)

private theorem liftSecondRow_comm :
    e.f 1 = P.d 1 0 ≫ liftFirstRow P Q s b hb e he +
      liftSecondRow P Q s b hb e he ≫ Q.d 2 1 := by
  have h := liftHigherRow_comp P Q s 0 (firstComparisonDefect P Q s b hb e he)
    (firstComparisonDefect_d P Q s b hb e he)
  change liftSecondRow P Q s b hb e he ≫ Q.d 2 1 =
    e.f 1 - P.d 1 0 ≫ liftFirstRow P Q s b hb e he at h
  calc
    _ = (e.f 1 - P.d 1 0 ≫ liftFirstRow P Q s b hb e he) +
        P.d 1 0 ≫ liftFirstRow P Q s b hb e he := (sub_add_cancel _ _).symm
    _ = _ := by rw [← h, add_comm]

private def successorComparisonDefect (n : ℕ)
    (a : P.X (n + 1) ⟶ Q.X (n + 2)) : P.X (n + 2) ⟶ Q.X (n + 2) :=
  e.f (n + 2) - P.d (n + 2) (n + 1) ≫ a

private theorem successorComparisonDefect_d (n : ℕ)
    (a : P.X n ⟶ Q.X (n + 1)) (a' : P.X (n + 1) ⟶ Q.X (n + 2))
    (h : e.f (n + 1) = P.d (n + 1) n ≫ a + a' ≫ Q.d (n + 2) (n + 1)) :
    successorComparisonDefect P Q e n a' ≫ Q.d (n + 2) (n + 1) = 0 := by
  rw [successorComparisonDefect, Preadditive.sub_comp, e.comm (n + 2) (n + 1), h,
    Preadditive.comp_add, ← Category.assoc, P.d_comp_d,
    zero_comp, zero_add, Category.assoc, sub_self]

private def liftSuccessorRow (n : ℕ)
    (a : P.X n ⟶ Q.X (n + 1)) (a' : P.X (n + 1) ⟶ Q.X (n + 2))
    (h : e.f (n + 1) = P.d (n + 1) n ≫ a + a' ≫ Q.d (n + 2) (n + 1)) :
    P.X (n + 2) ⟶ Q.X (n + 3) :=
  liftHigherRow P Q s (n + 1) (successorComparisonDefect P Q e n a')
    (successorComparisonDefect_d P Q e n a a' h)

private theorem liftSuccessorRow_comm (n : ℕ)
    (a : P.X n ⟶ Q.X (n + 1)) (a' : P.X (n + 1) ⟶ Q.X (n + 2))
    (h : e.f (n + 1) = P.d (n + 1) n ≫ a + a' ≫ Q.d (n + 2) (n + 1)) :
    e.f (n + 2) = P.d (n + 2) (n + 1) ≫ a' +
      liftSuccessorRow P Q s e n a a' h ≫ Q.d (n + 3) (n + 2) := by
  have hl := liftHigherRow_comp P Q s (n + 1) (successorComparisonDefect P Q e n a')
    (successorComparisonDefect_d P Q e n a a' h)
  change liftSuccessorRow P Q s e n a a' h ≫ Q.d (n + 3) (n + 2) =
    e.f (n + 2) - P.d (n + 2) (n + 1) ≫ a' at hl
  calc
    _ = (e.f (n + 2) - P.d (n + 2) (n + 1) ≫ a') +
        P.d (n + 2) (n + 1) ≫ a' := (sub_add_cancel _ _).symm
    _ = _ := by rw [← hl, add_comm]

/-- A zero-augmentation map has a compatible null-homotopy whose components
are actual maps of the original inner complexes. -/
def nullHomotopy : Homotopy e 0 :=
  Homotopy.mkInductive e
    (liftFirstRow P Q s b hb e he) (liftFirstRow_comp P Q s b hb e he).symm
    (liftSecondRow P Q s b hb e he) (liftSecondRow_comm P Q s b hb e he)
    (fun n ⟨a, a', h⟩ =>
      ⟨liftSuccessorRow P Q s e n a a' h, liftSuccessorRow_comm P Q s e n a a' h⟩)

/-- Maps with the same actual augmentation are homotopic by whole inner
chain maps, with the same split-row and relative-epimorphism data. -/
def homotopyOfSameAugmentation (e₁ e₂ : P ⟶ Q)
    (h : e₁.f 0 ≫ b = e₂.f 0 ≫ b) : Homotopy e₁ e₂ :=
  Homotopy.equivSubZero.invFun (nullHomotopy P Q s b hb (e₁ - e₂) (by
    rw [HomologicalComplex.sub_f_apply, Preadditive.sub_comp, h, sub_self]))

end ChainComplex.SplitRows
