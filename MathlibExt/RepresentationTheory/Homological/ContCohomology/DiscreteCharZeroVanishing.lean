/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.PositiveDegreeTorsion
public import MathlibExt.RepresentationTheory.Continuous.OfDiscrete
public import Mathlib.Algebra.Field.Basic

/-!
# Cohomology of discrete characteristic-zero coefficients

Positive-degree continuous cohomology of a profinite group with discrete
coefficients is integer torsion. Over a characteristic-zero field, each
positive integer acts invertibly, so this cohomology vanishes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ContinuousCohomology

variable {k : Type u} [Field k] [CharZero k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [ZeroDimensionalSpace G]

section TopologicalCoefficients

variable (A : TopRep.{w} k G) [DiscreteTopology A]

/-- Positive-degree cohomology classes vanish over a characteristic-zero field. -/
theorem eq_zero_succ_of_discrete_charZero
    (hA : ∀ a : A, IsOpen {g | A.ρ g a = a}) (n : ℕ)
    (x : continuousCohomology (n + 1) A) : x = 0 := by
  obtain ⟨m, hm, hmx⟩ := exists_nsmul_eq_zero_of_discreteTopology A hA n x
  have hm' : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hmx' : (m : k) • x = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul k] using hmx
  calc
    x = (m : k)⁻¹ • ((m : k) • x) := by
      rw [smul_smul, inv_mul_cancel₀ hm', one_smul]
    _ = 0 := by rw [hmx', smul_zero]

/-- Positive-degree cohomology is a zero module over a characteristic-zero field. -/
theorem isZero_succ_of_discrete_charZero
    (hA : ∀ a : A, IsOpen {g | A.ρ g a = a}) (n : ℕ) :
    IsZero (continuousCohomology (n + 1) A).toModuleCat := by
  letI : Subsingleton (continuousCohomology (n + 1) A) :=
    ⟨fun x y => (eq_zero_succ_of_discrete_charZero A hA n x).trans
      (eq_zero_succ_of_discrete_charZero A hA n y).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- A continuous discrete action supplies the open stabilizers used for vanishing. -/
theorem isZero_succ_of_continuous_discrete_charZero
    (hA : Continuous (fun x : G × A => A.ρ x.1 x.2)) (n : ℕ) :
    IsZero (continuousCohomology (n + 1) A).toModuleCat := by
  apply isZero_succ_of_discrete_charZero A _ n
  intro a
  have h : Continuous (fun g : G => A.ρ g a) :=
    hA.comp (continuous_id.prodMk continuous_const)
  exact (isOpen_discrete ({a} : Set A)).preimage h

end TopologicalCoefficients

section AlgebraicCoefficients

variable [DiscreteTopology k] (V : Type w) [AddCommGroup V] [Module k V]
  [DistribMulAction G V] [SMulCommClass G k V]

/-- A representation with open stabilizers has zero positive-degree cohomology
over a discrete characteristic-zero field. -/
theorem isZero_succ_of_algebraic_discrete_charZero
    (hV : ∀ v : V, IsOpen (MulAction.stabilizer G v : Set G)) (n : ℕ) :
    IsZero (continuousCohomology (n + 1) (TopRep.ofDiscrete k G V)).toModuleCat := by
  apply isZero_succ_of_discrete_charZero (TopRep.ofDiscrete k G V) _ n
  intro v
  exact (TopRep.ofDiscrete_isOpen_setOf_smul_eq_iff k G V v).mpr (hV v)

end AlgebraicCoefficients

end ContinuousCohomology
