/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.TangentFiber
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
Consumer tests for chosen generalized tangent fibers and their path correspondence.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed PointedTangent

universe v u

namespace PointedTangentFiberTest

noncomputable section

private def atFalse : 𝟙_ (Type) ⟶ Bool := ↾fun _ ↦ false
private def base : (Bool : Type) ⟶ ℕ := ↾fun b ↦ if b then 10 else 20
private def k : (ℕ : Type) ⟶ Bool := ↾fun n ↦ n % 2 == 1

/-- The base of the path is selected by `k`, not by a fixed ordinary point of `ℕ`. -/
private def path : {p : (Bool : Type) ⊗ ℕ ⟶ ℕ // zeroAt atFalse ℕ ≫ p = k ≫ base} :=
  ⟨↾fun (d, n) ↦ base (k n) + (if d then n else 0), by rfl⟩

example :
    uncurry (((fiberPathEquiv atFalse base k).symm path).1 ≫ fiberPath atFalse base) (true, 3) =
      13 := by
  rw [fiberPathEquiv_symm_path, uncurry_curry]
  rfl

example : ((fiberPathEquiv atFalse base k).symm path).1 ≫ fiberBase atFalse base = k :=
  ((fiberPathEquiv atFalse base k).symm path).2

example : fiberPathEquiv atFalse base k ((fiberPathEquiv atFalse base k).symm path) = path :=
  Equiv.apply_symm_apply _ _

section General

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {D S M N : C} [Closed D] (zero : 𝟙_ C ⟶ D) (x : S ⟶ M) (f : M ⟶ N)
  [HasPullback ((projection zero).app M) x] [HasPullback ((projection zero).app N) (x ≫ f)]

example : fiberMap zero (𝟙 S) f (x := x) (y := x ≫ f) (by simp) ≫ fiberBase zero (x ≫ f) =
    fiberBase zero x := by simp

example {P P' : C} (k : P ⟶ S) (l : P' ⟶ P)
    (q : {q : P ⟶ fiber zero x // q ≫ fiberBase zero x = k}) :
    (fiberPathEquiv zero x (l ≫ k) ⟨l ≫ q.1, by simp [q.2]⟩).1 =
      D ◁ l ≫ (fiberPathEquiv zero x k q).1 :=
  fiberPathEquiv_reindex zero x k l q

end General

end

end PointedTangentFiberTest
