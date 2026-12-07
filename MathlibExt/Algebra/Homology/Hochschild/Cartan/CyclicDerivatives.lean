/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CyclicPositions

/-!
# The cyclic norm's computed first-order coefficient

Differentiated powers of the actual signed rotation reindex by the
finite homotopy triangle. Their norm coefficient is F_n. A full
cyclic turn differentiates every original position, giving L_D.
The native geometric-sum identity then yields
F_n(1-t_n)=N_n H_n-L_D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open MathlibExt.LinearAlgebra

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.CyclicDerivatives

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
local notation "W" => NonUnital.chainLevel k A A
local notation "τ" => TangentFaces.cycle k A

/-- The positive native cyclic residue action is the corresponding actual endomorphism power. -/
theorem cyclicPower_nat (n j : ℕ) :
    (NonUnital.cyclicPowerMap k A n (j : ℤ)).hom = τ n ^ j := by
  simpa only [NonUnital.cyclicPowerMap, Int.cast_natCast] using
    TensorPower.consCyclicRepresentation_natCast k A n j

/-- A positive power complementary to j is its actual negative residue power. -/
theorem cyclicPower_negative (n m j : ℕ) (h : m + j = n + 1) :
    (NonUnital.cyclicPowerMap k A n (-(j : ℤ))).hom = τ n ^ m := by
  have hres : ((m : ℕ) : ZMod (n + 1)) = -((j : ℕ) : ZMod (n + 1)) := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [← Nat.cast_add, h]
    exact ZMod.natCast_self (n + 1)
  rw [NonUnital.cyclicPowerMap, Int.cast_neg, Int.cast_natCast, ← hres,
    TensorPower.consCyclicRepresentation_natCast]
  rfl

/-- The finite-index form of the computed power coefficient. -/
theorem powerCoefficient_fin (D : Derivation k A A) (n j : ℕ) :
    FirstOrder.powerCoefficient (τ n) (TangentFaces.cycleDot k A D n) j =
      ∑ r : Fin j, (τ n ^ r.val).comp
        ((TangentFaces.cycleDot k A D n).comp (τ n ^ (j - 1 - r.val))) := by
  rw [FirstOrder.powerCoefficient_sum]
  exact (Fin.sum_univ_eq_sum_range _ j).symm

/-- The actual first-order coefficient of the finite cyclic norm. -/
def normCoefficient (D : Derivation k A A) (n : ℕ) : Module.End k (W n) :=
  ∑ j : Fin (n + 1), FirstOrder.powerCoefficient (τ n) (TangentFaces.cycleDot k A D n) j.val

/-- Each differentiated power term is the reflected actual transgression term. -/
theorem reflected_term (D : Derivation k A A) (n : ℕ) (z : HomotopyTriangle n) :
    (τ n ^ z.2.val).comp
      ((TangentFaces.cycleDot k A D n).comp (τ n ^ (z.1.val - z.2.val))) =
        (transgressionTerm k A D n (homotopyTriangleReflection n z)).hom := by
  have hr : z.2.val ≤ z.1.val := by have := z.2.isLt; omega
  have hidx : (homotopyTriangleReflection n z).1.val + 1 = n + z.2.val - z.1.val := by
    dsimp only [homotopyTriangleReflection]
    have := z.1.isLt
    omega
  have hsum : (z.1.val - z.2.val + 1) +
      ((homotopyTriangleReflection n z).1.val + 1) = n + 1 := by
    rw [hidx]
    have := z.1.isLt
    omega
  simp only [transgressionTerm, ModuleCat.hom_comp, LinearMap.comp_assoc,
    TangentFaces.cycleDot]
  rw [cyclicPower_nat, cyclicPower_negative k A n (z.1.val - z.2.val + 1)
    ((homotopyTriangleReflection n z).1.val + 1) hsum]
  have hp : (τ n).comp (τ n ^ (z.1.val - z.2.val)) = τ n ^ (z.1.val - z.2.val + 1) := by
    rw [pow_succ', Module.End.mul_eq_comp]
  rw [LinearMap.comp_assoc, hp]
  rfl

/-- The native finite norm coefficient is exactly the explicit general transgression. -/
theorem normCoefficient_transgression (D : Derivation k A A) (n : ℕ) :
    normCoefficient k A D n = (transgression k A D n).hom := by
  rw [normCoefficient, Fin.sum_univ_succ]
  simp only [Fin.val_zero, FirstOrder.powerCoefficient, Fin.val_succ, zero_add,
    powerCoefficient_fin]
  rw [← Fintype.sum_sigma]
  change (∑ z : HomotopyTriangle n,
      (τ n ^ z.2.val).comp
        ((TangentFaces.cycleDot k A D n).comp (τ n ^ (z.1.val - z.2.val)))) = _
  simp only [reflected_term]
  rw [Equiv.sum_comp (homotopyTriangleReflection n)]
  rfl

/-- A full cyclic turn's computed coefficient is the actual Lie derivative. -/
theorem fullCycleCoefficient_lie (D : Derivation k A A) (n : ℕ) :
    FirstOrder.powerCoefficient (τ n) (TangentFaces.cycleDot k A D n) (n + 1) =
      (lieDerivative k A D n).hom := by
  rw [powerCoefficient_fin]
  have hterm (r : Fin (n + 1)) :
      (τ n ^ r.val).comp
        ((TangentFaces.cycleDot k A D n).comp (τ n ^ (n - r.val))) =
        (NonUnital.cyclicPowerMap k A n (-(r.val : ℤ)) ≫ headDerivative k A D n ≫
          NonUnital.cyclicPowerMap k A n (r.val : ℤ)).hom := by
    simp only [ModuleCat.hom_comp, LinearMap.comp_assoc, TangentFaces.cycleDot]
    rw [cyclicPower_nat, cyclicPower_negative k A n (n - r.val + 1) r.val (by have := r.isLt; omega)]
    have hp : (τ n).comp (τ n ^ (n - r.val)) = τ n ^ (n - r.val + 1) := by
      rw [pow_succ', Module.End.mul_eq_comp]
    rw [LinearMap.comp_assoc, hp]
    rfl
  simp only [hterm]
  simpa only [ModuleCat.hom_sum] using
    congrArg ModuleCat.Hom.hom (CyclicPositions.sum_head_conjugates k A D n)

/-- A full turn of the actual first-order rotation has the Lie derivative as its period defect.
No finite-order assumption is made for the first-order rotation. -/
theorem firstOrder_fullTurn (D : Derivation k A A) (n : ℕ) :
    TangentFaces.liftedCycle k A D n ^ (n + 1) =
      FirstOrder.lift LinearMap.id (lieDerivative k A D n).hom := by
  rw [TangentFaces.liftedCycle, FirstOrder.lift_pow, fullCycleCoefficient_lie]
  rw [show τ n ^ (n + 1) = 1 from TensorPower.consCyclicOperator_period k A n]
  rfl

/-- The native norm is the finite sum of the ordinary cyclic powers. -/
theorem norm_fin (n : ℕ) :
    (NonUnital.normMap k A n).hom = ∑ j : Fin (n + 1), τ n ^ j.val := by
  change TensorPower.consNorm k A n = _
  rw [TensorPower.consNorm_eq_sum]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

/-- The general transgression factorization follows from the actual first-order geometric sum. -/
theorem transgression_oneSubCycle (D : Derivation k A A) (n : ℕ) :
    transgression k A D n ≫ (𝟙 (W n) - NonUnital.cyclicMap k A n) =
      NonUnital.normMap k A n ≫ headDerivative k A D n - lieDerivative k A D n := by
  have h := mul_neg_geom_sum (FirstOrder.lift (τ n) (TangentFaces.cycleDot k A D n)) (n + 1)
  rw [FirstOrder.lift_norm] at h
  rw [← FirstOrder.lift_id, ← FirstOrder.lift_sub, FirstOrder.lift_pow,
    ← FirstOrder.lift_id, ← FirstOrder.lift_sub] at h
  have hperiod : τ n ^ (n + 1) = 1 := TensorPower.consCyclicOperator_period k A n
  rw [hperiod, sub_self, fullCycleCoefficient_lie, FirstOrder.lift_comp] at h
  have hc := FirstOrder.coefficient_eq_of_lift_eq h
  have hN : (∑ j ∈ Finset.range (n + 1), τ n ^ j) = (NonUnital.normMap k A n).hom := by
    rw [norm_fin, Fin.sum_univ_eq_sum_range]
  have hF : (∑ j ∈ Finset.range (n + 1),
      FirstOrder.powerCoefficient (τ n) (TangentFaces.cycleDot k A D n) j) =
      (transgression k A D n).hom := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact normCoefficient_transgression k A D n
  rw [hN, hF] at hc
  have hinv := congrArg ModuleCat.Hom.hom
    (NonUnital.normMap_comp_cyclicPowerMap k A n 1)
  rw [NonUnital.cyclicPowerMap_one] at hinv
  change (τ n).comp (NonUnital.normMap k A n).hom = (NonUnital.normMap k A n).hom at hinv
  apply ModuleCat.hom_ext
  simp only [ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id]
  have hdot : (TangentFaces.cycleDot k A D n).comp (NonUnital.normMap k A n).hom =
      (TangentFaces.head k A D n).comp (NonUnital.normMap k A n).hom := by
    rw [TangentFaces.cycleDot, LinearMap.comp_assoc, hinv]
  rw [hdot] at hc
  have heq := congrArg (fun f => (TangentFaces.head k A D n).comp
    (NonUnital.normMap k A n).hom + f) hc
  simpa only [LinearMap.zero_sub, LinearMap.neg_comp, add_assoc,
    add_neg_cancel_left, sub_eq_add_neg] using heq

end ModuleCat.Algebra.Hochschild.Cartan.CyclicDerivatives
