/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.CrossedProduct.HaarTwistedCore.MultiplierActions
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.MeasureTheory.Measure.Count

/-!
# Right-translation order and star inversion on the symmetric group

Counting Haar measure on `S₃` and the trivial complex coefficient action distinguish
`R_(g*h) = R_h ∘ R_g` from forward composition for two noncommuting transpositions.
A nonreal impulse also distinguishes the inverse translation in `(L_k f)⁎ = R_(k⁻¹) f⁎`.
-/

noncomputable section
open MeasureTheory
open scoped CStarAlgebra CompactlySupported NNReal

namespace HaarGroupActionsS3Smoke

private abbrev G := Equiv.Perm (Fin 3)
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩
local instance : Fintype G := inferInstanceAs (Fintype (Equiv.Perm (Fin 3)))
local instance : MeasurableSpace G := borel G
local instance : BorelSpace G := ⟨rfl⟩
local instance : IsTopologicalGroup G where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

local instance : (Measure.count : Measure G).IsHaarMeasure := by
  refine Measure.isHaarMeasure_of_isCompact_nonempty_interior Measure.count
    ({(1 : G)} : Set G) (Set.finite_singleton _).isCompact ?_ ?_ ?_
  · have hopen : IsOpen ({(1 : G)} : Set G) := isOpen_discrete _
    simpa only [hopen.interior_eq] using Set.singleton_nonempty (1 : G)
  · simp
  · simp

private abbrev action := PointNormCStarAction.trivial G ℂ
private abbrev Core := HaarTwistedCore.Carrier (Measure.count : Measure G) action
private def g : G := Equiv.swap 0 1
private def h : G := Equiv.swap 1 2
private abbrev k : G := g * h

private theorem product_ne_reverse : k ≠ h * g := by decide
private theorem inverse_ne_product : k⁻¹ ≠ k := by decide

-- The actual modular character is one; no replacement character or norm is installed.
private theorem modular_eq_one (s : G) : Measure.modularCharacter s = 1 :=
  IsOfFinOrder.eq_one (show 0 ≤ Measure.modularCharacter s from zero_le)
    ((Measure.modularCharacter (G := G)).isOfFinOrder (isOfFinOrder_of_finite s))

private def impulse (a : ℂ) : C_c(G, ℂ) where
  toFun s := if s = 1 then a else 0
  continuous_toFun := continuous_of_discreteTopology
  hasCompactSupport' := HasCompactSupport.of_compactSpace _

private def coefficient (a : ℂ) : Core :=
  HaarTwistedCore.fromCc (Measure.count : Measure G) action (impulse a)

private theorem coefficient_apply (a : ℂ) (s : G) :
    coefficient a s = if s = 1 then a else 0 := rfl

private abbrev L (s : G) : Core →ₗ[ℂ] Core :=
  HaarTwistedCore.groupLeft (Measure.count : Measure G) action s
private abbrev R (s : G) : Core →ₗ[ℂ] Core :=
  HaarTwistedCore.groupRight (Measure.count : Measure G) action s

private theorem left_apply (s : G) (f : Core) (t : G) : L s f t = f (s⁻¹ * t) := by
  rw [HaarTwistedCore.groupLeft_apply, PointNormCStarAction.trivial_apply]

private theorem right_apply (s : G) (f : Core) (t : G) : R s f t = f (t * s⁻¹) := by
  rw [HaarTwistedCore.groupRight_apply, modular_eq_one]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_smul]

private theorem left_coefficient_apply (a : ℂ) (s t : G) :
    L s (coefficient a) t = if t = s then a else 0 := by
  rw [left_apply, coefficient_apply]
  simp only [inv_mul_eq_one, eq_comm]

private theorem right_coefficient_apply (a : ℂ) (s t : G) :
    R s (coefficient a) t = if t = s then a else 0 := by
  rw [right_apply, coefficient_apply]
  simp only [mul_inv_eq_one]

private theorem reverse_order (f : Core) : R k f = R h (R g f) :=
  congrArg (fun T : Core →ₗ[ℂ] Core => T f)
    (HaarTwistedCore.groupRight_mul (Measure.count : Measure G) action g h)

private theorem forward_order (f : Core) : R (h * g) f = R g (R h f) :=
  congrArg (fun T : Core →ₗ[ℂ] Core => T f)
    (HaarTwistedCore.groupRight_mul (Measure.count : Measure G) action h g)

-- The public composition law is tested on the nonzero identity impulse.
example : R k (coefficient 1) = R h (R g (coefficient 1)) := reverse_order _

-- Reversing the order moves the impulse to a different group element.
example :
    R k (coefficient 1) k = 1 ∧
    R k (coefficient 1) (h * g) = 0 ∧
    R h (R g (coefficient 1)) k = 1 ∧
    R g (R h (coefficient 1)) k = 0 ∧
    R g (R h (coefficient 1)) (h * g) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (right_coefficient_apply (1 : ℂ) k k).trans (ite_eq_left rfl)
  · exact (right_coefficient_apply (1 : ℂ) k (h * g)).trans
      (ite_eq_right product_ne_reverse.symm)
  · exact (congrArg (fun f : Core => f k) (reverse_order (coefficient 1))).symm.trans
      ((right_coefficient_apply (1 : ℂ) k k).trans (ite_eq_left rfl))
  · exact (congrArg (fun f : Core => f k) (forward_order (coefficient 1))).symm.trans
      ((right_coefficient_apply (1 : ℂ) (h * g) k).trans (ite_eq_right product_ne_reverse))
  · exact (congrArg (fun f : Core => f (h * g)) (forward_order (coefficient 1))).symm.trans
      ((right_coefficient_apply (1 : ℂ) (h * g) (h * g)).trans (ite_eq_left rfl))

example : R k (coefficient 1) ≠ R g (R h (coefficient 1)) := by
  intro heq
  have hleft : R k (coefficient 1) k = (1 : ℂ) :=
    (right_coefficient_apply (1 : ℂ) k k).trans (ite_eq_left rfl)
  have hright : R g (R h (coefficient 1)) k = (0 : ℂ) :=
    (congrArg (fun f : Core => f k) (forward_order (coefficient 1))).symm.trans
      ((right_coefficient_apply (1 : ℂ) (h * g) k).trans (ite_eq_right product_ne_reverse))
  have hvalue := congrArg (fun f : Core => f k) heq
  exact one_ne_zero ((hleft.symm.trans hvalue).trans hright)

private theorem star_apply (f : Core) (s : G) : (star f : Core) s = star (f s⁻¹) := by
  change HaarTwistedCore.crossedStar (Measure.count : Measure G) action f s = _
  rw [HaarTwistedCore.crossedStar_apply, modular_eq_one]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_smul,
    PointNormCStarAction.trivial_apply]

private theorem inverse_right_star (f : Core) : star (L k f) = R k⁻¹ (star f) :=
  HaarTwistedCore.crossedStar_groupLeft (Measure.count : Measure G) action k f

private theorem nonreal_star : star (1 + Complex.I : ℂ) = 1 - Complex.I := by
  simp only [star_add, star_one, Complex.star_def, Complex.conj_I, sub_eq_add_neg]

-- This invokes the public star/left-translation identity, using a three-cycle k.
example : star (L k (coefficient (1 + Complex.I))) =
    R k⁻¹ (star (coefficient (1 + Complex.I))) := inverse_right_star _

example :
    (star (L k (coefficient (1 + Complex.I))) : Core) k⁻¹ = 1 - Complex.I ∧
    R k⁻¹ (star (coefficient (1 + Complex.I))) k⁻¹ = 1 - Complex.I ∧
    (star (L k (coefficient (1 + Complex.I))) : Core) k = 0 := by
  have hleft :
      (star (L k (coefficient (1 + Complex.I))) : Core) k⁻¹ = 1 - Complex.I := by
    rw [star_apply, inv_inv, left_coefficient_apply]
    rw [ite_eq_left (rfl : k = k), nonreal_star]
  refine ⟨hleft, ?_, ?_⟩
  · exact (congrArg (fun f : Core => f k⁻¹)
      (inverse_right_star (coefficient (1 + Complex.I)))).symm.trans hleft
  · rw [star_apply, left_coefficient_apply]
    rw [ite_eq_right inverse_ne_product, star_zero]

end HaarGroupActionsS3Smoke
