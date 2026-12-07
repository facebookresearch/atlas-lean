/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.TangentFaces
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tensor positions and the full cyclic derivative

A coefficient-head derivative conjugated by the native cyclic powers
is the derivative of its original tensor position. Summing the positions
recovers the actual Lie derivative. This identifies the first-order
coefficient of a full cyclic turn without an assumed Cartan identity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.CyclicPositions

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
local notation "W" => NonUnital.chainLevel k A A

/-- The actual operator differentiating one original tensor position. -/
def position (D : Derivation k A A) (n : ℕ) (i : Fin (n + 1)) : W n ⟶ W n :=
  ModuleCat.ofHom
    ((TensorPower.consEquiv k A n).symm.toLinearMap.comp
      ((TensorDerivation.partial D.toLinearMap (n + 1) i).comp
        (TensorPower.consEquiv k A n).toLinearMap))

/-- The existing tensor-word identification gives the specified original position. -/
theorem position_coordinates (D : Derivation k A A) (n : ℕ) (i : Fin (n + 1)) (x : W n) :
    TensorPower.consEquiv k A n ((position k A D n i).hom x) =
      TensorDerivation.partial D.toLinearMap (n + 1) i (TensorPower.consEquiv k A n x) := by
  exact (TensorPower.consEquiv k A n).apply_symm_apply _

/-- Position zero is the existing coefficient-head derivative. -/
theorem position_zero (D : Derivation k A A) (n : ℕ) :
    position k A D n 0 = headDerivative k A D n := by
  apply ModuleCat.hom_ext
  apply ModuleCat.Algebra.Hochschild.tensorPower_ext
  intro m a
  apply (TensorPower.consEquiv k A n).injective
  rw [position_coordinates, headDerivative_tprod, TensorPower.consEquiv_tmul,
    TensorDerivation.partial_tprod]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

/-- The native signed rotation moves a tensor-position derivative to its successor. -/
theorem position_cycle_step (D : Derivation k A A) (n : ℕ) (i : Fin n) :
    NonUnital.cyclicMap k A n ≫ position k A D n i.succ =
      position k A D n i.castSucc ≫ NonUnital.cyclicMap k A n := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (TensorPower.consEquiv k A n).injective
  rw [position_coordinates, TensorPower.consCyclicOperator_coordinates,
    TensorPower.consCyclicOperator_coordinates, position_coordinates]
  change TensorDerivation.partial D.toLinearMap (n + 1) i.succ
      (TensorPower.cyclicEquiv k A n _) =
    TensorPower.cyclicEquiv k A n _
  rw [TensorPower.cyclicEquiv_apply, TensorPower.cyclicEquiv_apply, map_smul]
  congr 1
  have hi : i.castSucc ≠ Fin.last n := by
    intro h
    have := congrArg Fin.val h
    have := i.isLt
    omega
  have hrot : finRotate (n + 1) i.castSucc = i.succ := by
    apply Fin.ext
    rw [coe_finRotate_of_ne_last hi]
    rfl
  simpa only [hrot] using TensorDerivation.partial_reindex D.toLinearMap
    (n + 1) (finRotate (n + 1)) i.castSucc _

/-- The successor position is the actual cyclic conjugate of the preceding position. -/
theorem position_successor_conjugate (D : Derivation k A A) (n : ℕ) (i : Fin n) :
    NonUnital.cyclicPowerMap k A n (-1) ≫ position k A D n i.castSucc ≫
      NonUnital.cyclicPowerMap k A n 1 = position k A D n i.succ := by
  have h := congrArg (fun f => NonUnital.cyclicPowerMap k A n (-1) ≫ f)
    (position_cycle_step k A D n i)
  simp_rw [← NonUnital.cyclicPowerMap_one] at h
  simpa only [← Category.assoc, NonUnital.cyclicPowerMap_comp,
    neg_add_cancel, NonUnital.cyclicPowerMap_zero, Category.id_comp] using h.symm

/-- Each original position is its native signed cyclic head conjugate. -/
theorem position_conjugate (D : Derivation k A A) (n : ℕ) (i : Fin (n + 1)) :
    NonUnital.cyclicPowerMap k A n (-(i.val : ℤ)) ≫ headDerivative k A D n ≫
      NonUnital.cyclicPowerMap k A n (i.val : ℤ) = position k A D n i := by
  induction i using Fin.induction with
  | zero =>
      simp only [Fin.val_zero, Nat.cast_zero, neg_zero, NonUnital.cyclicPowerMap_zero,
        Category.id_comp, Category.comp_id]
      exact (position_zero k A D n).symm
  | succ i hi =>
      have hleft : NonUnital.cyclicPowerMap k A n (-(i.succ.val : ℤ)) =
          NonUnital.cyclicPowerMap k A n (-1) ≫
            NonUnital.cyclicPowerMap k A n (-(i.castSucc.val : ℤ)) := by
        rw [NonUnital.cyclicPowerMap_comp]
        congr 1
        omega
      have hright : NonUnital.cyclicPowerMap k A n (i.succ.val : ℤ) =
          NonUnital.cyclicPowerMap k A n (i.castSucc.val : ℤ) ≫
            NonUnital.cyclicPowerMap k A n 1 := by
        rw [NonUnital.cyclicPowerMap_comp]
        congr 1
        omega
      calc
        _ = NonUnital.cyclicPowerMap k A n (-1) ≫
            (NonUnital.cyclicPowerMap k A n (-(i.castSucc.val : ℤ)) ≫
              headDerivative k A D n ≫ NonUnital.cyclicPowerMap k A n (i.castSucc.val : ℤ)) ≫
            NonUnital.cyclicPowerMap k A n 1 := by rw [hleft, hright]; simp only [Category.assoc]
        _ = _ := by rw [hi, position_successor_conjugate]

/-- The sum of the actual cyclic head conjugates is the original tensor-factor Lie derivative. -/
theorem sum_head_conjugates (D : Derivation k A A) (n : ℕ) :
    (∑ i : Fin (n + 1), NonUnital.cyclicPowerMap k A n (-(i.val : ℤ)) ≫
      headDerivative k A D n ≫ NonUnital.cyclicPowerMap k A n (i.val : ℤ)) =
        lieDerivative k A D n := by
  simp only [position_conjugate]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (TensorPower.consEquiv k A n).injective
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, map_sum, position_coordinates]
  exact (TensorDerivation.level_coordinates D.toLinearMap n x).symm

/-- A positive cyclic window differentiates the original j-th factor and rotates its i-th factor to the head. -/
def windowTerm (D : Derivation k A A) (n : ℕ) (p : HomotopyWindow n) :
    W n ⟶ W (n + 1) :=
  position k A D n ⟨p.val.2, by have := p.property; omega⟩ ≫
    NonUnital.cyclicPowerMap k A n (-(p.val.1 : ℤ)) ≫ NonUnital.extraDegeneracy k A n

/-- The transgression triangle and the positive cyclic-window construction are the same actual operators. -/
theorem triangle_window (D : Derivation k A A) (n : ℕ) (z : HomotopyTriangle n) :
    transgressionTerm k A D n z ≫ NonUnital.extraDegeneracy k A n =
      windowTerm k A D n (homotopyWindowEquiv n z) := by
  dsimp only [windowTerm]
  rw [← position_conjugate]
  simp only [Category.assoc, NonUnital.cyclicPowerMap_comp]
  dsimp only [transgressionTerm, homotopyWindowEquiv]
  congr 2
  have := z.2.isLt
  omega

/-- The general higher E is exactly the signed finite 1≤i≤j≤n cyclic-window construction. -/
theorem higherHomotopy_windows (D : Derivation k A A) (n : ℕ) :
    higherHomotopy k A D n = -∑ p : HomotopyWindow n, windowTerm k A D n p := by
  simp only [higherHomotopy, transgression, sum_comp, triangle_window]
  rw [Equiv.sum_comp (homotopyWindowEquiv n)]

end ModuleCat.Algebra.Hochschild.Cartan.CyclicPositions
