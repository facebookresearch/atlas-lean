/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.SplitInvolution
public import Mathlib.Data.ZMod.Basic

/-!
# Split block involutions and noncommuting corner coefficients

The rank-one pair (1,1) gives an involution over the integers and modulo
two, while (2,1) fails the square identity. A rectangular integer frame
conjugates the scalar corner five into entries ten and five. A matrix
coefficient frame also detects the ordered product v*x*u. The singleton
index occupies universe one, independently of the finite row index.
-/

set_option autoImplicit false

open scoped BigOperators

namespace SplitInvolutionTests

private def U : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 1
private def V : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 1
private lemma UV : U * V = 1 := by decide

example : Matrix.splitInvolution U V * Matrix.splitInvolution U V = 1 :=
  Matrix.splitInvolution_mul_self U V UV

example : (Matrix.splitInvolutionUnit U V UV).inv = Matrix.splitInvolution U V :=
  Matrix.splitInvolutionUnit_inv U V UV

private def badU : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 2

example : (Matrix.splitInvolution badU V * Matrix.splitInvolution badU V)
    (Sum.inl 0) (Sum.inl 0) = 2 := by decide

example : Matrix.splitInvolution badU V * Matrix.splitInvolution badU V ≠ 1 := by decide

private def U₂ : Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ _ => 1
private def V₂ : Matrix (Fin 1) (Fin 1) (ZMod 2) := fun _ _ => 1

example : Matrix.splitInvolution U₂ V₂ * Matrix.splitInvolution U₂ V₂ = 1 :=
  Matrix.splitInvolution_mul_self U₂ V₂ (by decide)

private def u : Fin 2 → ℤ := ![2, 1]
private def v : Fin 2 → ℤ := ![0, 1]
private lemma normalized : (∑ j, u j * v j) = 1 := by decide
private abbrev frame : (Matrix (PUnit.{2} ⊕ Fin 2) (PUnit.{2} ⊕ Fin 2) ℤ)ˣ :=
  Matrix.normalizedFrameUnit u v normalized

example : frame.val * frame.val = 1 :=
  Matrix.splitInvolution_mul_self (Matrix.replicateRow PUnit.{2} u)
    (Matrix.replicateCol PUnit.{2} v)
    (Matrix.normalizedRow_mul_column u v normalized)

private abbrev corner : Matrix (PUnit.{2} ⊕ Fin 2) (PUnit.{2} ⊕ Fin 2) ℤ :=
  frame.inv * Matrix.normalizedFrameCorner (J := Fin 2) (5 : ℤ) * frame.val

private lemma corner_eq :
    corner = Matrix.fromBlocks (0 : Matrix PUnit.{2} PUnit.{2} ℤ)
      (0 : Matrix PUnit.{2} (Fin 2) ℤ) (0 : Matrix (Fin 2) PUnit.{2} ℤ)
        (Matrix.of (fun i j : Fin 2 => v i * 5 * u j)) :=
  Matrix.normalizedFrameUnit_conjugateCorner.{0, 0, 1} u v normalized 5

example : corner (Sum.inr 1) (Sum.inr 0) = 10 := by
  exact congrArg (fun m : Matrix (PUnit.{2} ⊕ Fin 2) (PUnit.{2} ⊕ Fin 2) ℤ =>
    m (Sum.inr 1) (Sum.inr 0)) corner_eq

example : corner (Sum.inr 1) (Sum.inr 1) = 5 := by
  exact congrArg (fun m : Matrix (PUnit.{2} ⊕ Fin 2) (PUnit.{2} ⊕ Fin 2) ℤ =>
    m (Sum.inr 1) (Sum.inr 1)) corner_eq

example : corner (Sum.inl PUnit.unit) (Sum.inl PUnit.unit) = 0 := by
  exact congrArg (fun m : Matrix (PUnit.{2} ⊕ Fin 2) (PUnit.{2} ⊕ Fin 2) ℤ =>
    m (Sum.inl PUnit.unit) (Sum.inl PUnit.unit)) corner_eq

private abbrev B := Matrix (Fin 2) (Fin 2) ℤ
private def shear : B := ![![1, 1], ![0, 1]]
private def inverseShear : B := ![![1, -1], ![0, 1]]
private def lowerUnit : B := ![![0, 0], ![1, 0]]
private def uB : Fin 1 → B := fun _ => shear
private def vB : Fin 1 → B := fun _ => inverseShear
private lemma normalizedB : (∑ j, uB j * vB j) = 1 := by decide
private abbrev frameB : (Matrix (PUnit.{2} ⊕ Fin 1) (PUnit.{2} ⊕ Fin 1) B)ˣ :=
  Matrix.normalizedFrameUnit uB vB normalizedB

example : frameB.val * frameB.val = 1 :=
  Matrix.splitInvolution_mul_self (Matrix.replicateRow PUnit.{2} uB)
    (Matrix.replicateCol PUnit.{2} vB)
    (Matrix.normalizedRow_mul_column uB vB normalizedB)

example :
    (frameB.inv * Matrix.normalizedFrameCorner (J := Fin 1) lowerUnit * frameB.val)
      (Sum.inr 0) (Sum.inr 0) 0 0 = -1 := by
  rw [Matrix.normalizedFrameUnit_conjugateCorner uB vB normalizedB lowerUnit]
  rfl

example :
    (frameB.inv * Matrix.normalizedFrameCorner (J := Fin 1) lowerUnit * frameB.val)
      (Sum.inr 0) (Sum.inr 0) ≠ lowerUnit := by
  rw [Matrix.normalizedFrameUnit_conjugateCorner uB vB normalizedB lowerUnit]
  decide

end SplitInvolutionTests
