/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ArrowVertexModels
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-!
# The Ext degree shift between two vertices

For the source vertex `s0(A) = (A → 0)` and target vertex `s1(B) = (0 → B)`,
the connecting map of `s1(B) → diag(B) → s0(B)` identifies degree `n+1` Ext
in the arrow-diagram category with degree `n` Ext in the base category.
The comparison uses exact evaluation adjunctions and the actual vertex
sequence. No projectivity of `A`, injective-preservation hypothesis on an
arbitrary restriction functor, or comparison isomorphism is an input.

The exact-adjunction comparison and the long exact Ext sequence are
Mathlib's native constructions. The degree shift is the comparison obtained
from their actual connecting map.

Place: CategoryTheory/homological-algebra/resolutions-and-derived-functors |
  Ext groups and their computation by resolutions
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open scoped ZeroObject

universe u v e e'

namespace CategoryTheory.ArrowVertex

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasExt.{e} C] [HasExt.{e'} (Diagrams C)]

/-- Ext from the source vertex to a diagonal diagram vanishes in every degree. -/
theorem diagonalExt_eq_zero (A B : C) (n : ℕ)
    (x : Ext.{e'} ((source C).obj A) ((diagonal C).obj B) n) : x = 0 := by
  let E : Ext.{e} (0 : C) B n ≃+
      Ext.{e'} ((source C).obj A) ((diagonal C).obj B) n :=
    (evalTargetAdjunction C).extEquiv
    (X := (source C).obj A) (Y := B) (n := n)
  have hz : E.symm x = 0 := by
    cases n with
    | zero =>
        apply Ext.addEquiv₀.injective
        exact (Limits.isZero_zero C).eq_of_src _ _
    | succ n =>
        exact Ext.eq_zero_of_projective (E.symm x)
  exact E.symm.injective (hz.trans (map_zero E.symm).symm)

/-- Exact evaluation at the source identifies the two source-vertex Ext groups. -/
def baseSourceExtEquiv (A B : C) (n : ℕ) :
    Ext.{e} A B n ≃+ Ext.{e'} ((source C).obj A) ((source C).obj B) n :=
  (evalSourceAdjunction C).extEquiv

/-- The actual connecting homomorphism of the vertex sequence. -/
def connecting (A B : C) (n : ℕ) :
    Ext.{e'} ((source C).obj A) ((source C).obj B) n →+
      Ext.{e'} ((source C).obj A) ((target C).obj B) (n + 1) :=
  (sequence_shortExact C B).extClass.postcomp ((source C).obj A) rfl

theorem connecting_injective (A B : C) (n : ℕ) :
    Function.Injective (connecting A B n) := by
  intro x y hxy
  have hzero : connecting A B n (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₃
    (sequence_shortExact C B) (X := (source C).obj A) (x - y) rfl hzero
  rw [diagonalExt_eq_zero A B n z, Ext.zero_comp] at hz
  exact sub_eq_zero.mp hz.symm

theorem connecting_surjective (A B : C) (n : ℕ) :
    Function.Surjective (connecting A B n) := by
  intro z
  exact Ext.covariant_sequence_exact₁ (sequence_shortExact C B) (X := (source C).obj A) z
    (diagonalExt_eq_zero A B (n + 1)
      (z.comp (Ext.mk₀ ((inclusion C).app B)) (add_zero (n + 1)))) rfl

/-- The connecting map is bijective because the two diagonal Ext terms vanish. -/
def connectingEquiv (A B : C) (n : ℕ) :
    Ext.{e'} ((source C).obj A) ((source C).obj B) n ≃+
      Ext.{e'} ((source C).obj A) ((target C).obj B) (n + 1) :=
  AddEquiv.ofBijective (connecting A B n)
    ⟨connecting_injective A B n, connecting_surjective A B n⟩

/-- The canonical all-degree Ext comparison between the two vertices. -/
def degreeShiftEquiv (A B : C) (n : ℕ) :
    Ext.{e'} ((source C).obj A) ((target C).obj B) (n + 1) ≃+ Ext.{e} A B n :=
  (connectingEquiv A B n).symm.trans (baseSourceExtEquiv A B n).symm

/-- The inverse comparison is the source-evaluation comparison followed by
the actual vertex connecting map. -/
theorem degreeShiftEquiv_symm_apply (A B : C) (n : ℕ) (x : Ext.{e} A B n) :
    (degreeShiftEquiv A B n).symm x =
      (baseSourceExtEquiv A B n x).comp (sequence_shortExact C B).extClass rfl :=
  rfl

/-- Coefficient naturality of the actual connecting map. -/
theorem connecting_naturality_right (A : C) {B B' : C} (f : B ⟶ B')
    (n : ℕ) (x : Ext.{e'} ((source C).obj A) ((source C).obj B) n) :
    (connecting A B n x).comp (Ext.mk₀ ((target C).map f)) (add_zero (n + 1)) =
      connecting A B' n (x.comp (Ext.mk₀ ((source C).map f)) (add_zero n)) := by
  have h := ShortComplex.ShortExact.extClass_naturality
    (sequence_shortExact C B) (sequence_shortExact C B') (sequenceMap C f)
  change (sequence_shortExact C B).extClass.comp (Ext.mk₀ ((target C).map f))
      (add_zero 1) =
    (Ext.mk₀ ((source C).map f)).comp (sequence_shortExact C B').extClass
      (zero_add 1) at h
  simpa only [connecting, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_second_deg_zero] using
    congrArg (fun z => x.comp z rfl) h

/-- Source naturality of the connecting map is ordinary Ext composition. -/
theorem connecting_naturality_left {A A' : C} (g : A' ⟶ A) (B : C)
    (n : ℕ) (x : Ext.{e'} ((source C).obj A) ((source C).obj B) n) :
    (Ext.mk₀ ((source C).map g)).comp (connecting A B n x) (zero_add (n + 1)) =
      connecting A' B n
        ((Ext.mk₀ ((source C).map g)).comp x (zero_add n)) := by
  simpa only [connecting] using
    (Ext.comp_assoc (Ext.mk₀ ((source C).map g)) x
       (sequence_shortExact C B).extClass (zero_add n) rfl
       (by simp only [zero_add])).symm

/-- The inverse degree shift respects coefficient maps, with the actual
target-vertex map on the arrow category. -/
theorem degreeShiftEquiv_symm_naturality_right (A : C) {B B' : C}
    (f : B ⟶ B') (n : ℕ) (x : Ext.{e} A B n) :
    ((degreeShiftEquiv A B n).symm x).comp
        (Ext.mk₀ ((target C).map f)) (add_zero (n + 1)) =
      (degreeShiftEquiv A B' n).symm
        (x.comp (Ext.mk₀ f) (add_zero n)) := by
  change (connecting A B n (baseSourceExtEquiv A B n x)).comp
      (Ext.mk₀ ((target C).map f)) (add_zero (n + 1)) =
    connecting A B' n (baseSourceExtEquiv A B' n
      (x.comp (Ext.mk₀ f) (add_zero n)))
  rw [connecting_naturality_right]
  exact congrArg (connecting A B' n)
    ((evalSourceAdjunction C).extEquiv_naturality_right₀ x f).symm

/-- The inverse degree shift respects source maps by precomposition. -/
theorem degreeShiftEquiv_symm_naturality_left {A A' : C} (g : A' ⟶ A)
    (B : C) (n : ℕ) (x : Ext.{e} A B n) :
    (Ext.mk₀ ((source C).map g)).comp
        ((degreeShiftEquiv A B n).symm x) (zero_add (n + 1)) =
      (degreeShiftEquiv A' B n).symm
        ((Ext.mk₀ g).comp x (zero_add n)) := by
  change (Ext.mk₀ ((source C).map g)).comp
      (connecting A B n (baseSourceExtEquiv A B n x)) (zero_add (n + 1)) =
    connecting A' B n (baseSourceExtEquiv A' B n
      ((Ext.mk₀ g).comp x (zero_add n)))
  rw [connecting_naturality_left]
  exact congrArg (connecting A' B n)
    ((evalSourceAdjunction C).extEquiv_naturality_left₀
      ((source C).map g) x).symm

/-- The degree-shift comparison respects the actual target-vertex coefficient map. -/
theorem degreeShiftEquiv_naturality_right (A : C) {B B' : C}
    (f : B ⟶ B') (n : ℕ)
    (z : Ext.{e'} ((source C).obj A) ((target C).obj B) (n + 1)) :
    degreeShiftEquiv A B' n
        (z.comp (Ext.mk₀ ((target C).map f)) (add_zero (n + 1))) =
      (degreeShiftEquiv A B n z).comp (Ext.mk₀ f) (add_zero n) := by
  apply (degreeShiftEquiv A B' n).symm.injective
  simpa only [AddEquiv.symm_apply_apply] using
    degreeShiftEquiv_symm_naturality_right A f n (degreeShiftEquiv A B n z)

/-- The degree-shift comparison respects the actual source-vertex source map. -/
theorem degreeShiftEquiv_naturality_left {A A' : C} (g : A' ⟶ A)
    (B : C) (n : ℕ)
    (z : Ext.{e'} ((source C).obj A) ((target C).obj B) (n + 1)) :
    degreeShiftEquiv A' B n
        ((Ext.mk₀ ((source C).map g)).comp z (zero_add (n + 1))) =
      (Ext.mk₀ g).comp (degreeShiftEquiv A B n z) (zero_add n) := by
  apply (degreeShiftEquiv A' B n).symm.injective
  simpa only [AddEquiv.symm_apply_apply] using
    degreeShiftEquiv_symm_naturality_left g B n (degreeShiftEquiv A B n z)

end CategoryTheory.ArrowVertex
