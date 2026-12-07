/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.SecondHomotopy
public import MathlibExt.LinearAlgebra.FirstOrderCoefficients

/-!
# The general cyclic Cartan homotopy

The transgression is the finite triangle
F_n = Σ_(1≤j≤n) Σ_(0≤r<j) P_n(-j) H_n P_n(r).
The upward homotopy is E_n=-F_n s_n, using the existing signed cyclic
powers, coefficient-head derivative and front-unit insertion.

The equivalent indices i=j-r satisfy 1≤i≤j≤n, giving the general
higher Cartan construction. There are no homotopy-identity fields.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped BigOperators TensorProduct

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan

/-- The actual finite triangle indexes positive j and the prefix r<j. -/
abbrev HomotopyTriangle (n : ℕ) := Σ j : Fin n, Fin (j.val + 1)

/-- The equivalent positive cyclic-window indices are 1≤i≤j≤n. -/
abbrev HomotopyWindow (n : ℕ) :=
  {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ n}

/-- The cyclic window begins at i=j-r and differentiates the original j-th factor. -/
def homotopyWindowEquiv (n : ℕ) : HomotopyTriangle n ≃ HomotopyWindow n where
  toFun z := ⟨(z.1.val + 1 - z.2.val, z.1.val + 1), by
    have := z.1.isLt
    have := z.2.isLt
    omega⟩
  invFun p := ⟨⟨p.val.2 - 1, by have := p.property; omega⟩,
    ⟨p.val.2 - p.val.1, by have := p.property; omega⟩⟩
  left_inv z := by
    rcases z with ⟨j, r⟩
    have hj : (j.val + 1 - 1) = j.val := by omega
    apply Sigma.ext
    · apply Fin.ext; exact hj
    · apply (Fin.heq_ext_iff (by omega)).mpr
      have := r.isLt
      omega
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> have := p.property <;> omega

/-- The triangle involution reindexes differentiated powers of the actual finite cyclic norm. -/
def homotopyTriangleReflection (n : ℕ) : HomotopyTriangle n ≃ HomotopyTriangle n where
  toFun z := ⟨⟨n + z.2.val - z.1.val - 1, by
      have := z.1.isLt; have := z.2.isLt; omega⟩,
    ⟨z.2.val, by have := z.1.isLt; have := z.2.isLt; omega⟩⟩
  invFun z := ⟨⟨n + z.2.val - z.1.val - 1, by
      have := z.1.isLt; have := z.2.isLt; omega⟩,
    ⟨z.2.val, by have := z.1.isLt; have := z.2.isLt; omega⟩⟩
  left_inv z := by
    rcases z with ⟨j, r⟩
    apply Sigma.ext
    · apply Fin.ext
      have := j.isLt
      have := r.isLt
      omega
    · have := j.isLt
      have := r.isLt
      apply (Fin.heq_ext_iff (by omega)).mpr
      rfl
  right_inv z := by
    rcases z with ⟨j, r⟩
    apply Sigma.ext
    · apply Fin.ext
      have := j.isLt
      have := r.isLt
      omega
    · have := j.isLt
      have := r.isLt
      apply (Fin.heq_ext_iff (by omega)).mpr
      rfl

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]

/-- An individual finite cyclic transgression term uses the actual canonical operators. -/
def transgressionTerm (D : Derivation k A A) (n : ℕ) (z : HomotopyTriangle n) :
    NonUnital.chainLevel k A A n ⟶ NonUnital.chainLevel k A A n :=
  NonUnital.cyclicPowerMap k A n (-((z.1.val + 1 : ℕ) : ℤ)) ≫
    headDerivative k A D n ≫ NonUnital.cyclicPowerMap k A n (z.2.val : ℤ)

/-- The general finite transgression is an actual sum of cyclic/head operators. -/
def transgression (D : Derivation k A A) (n : ℕ) :
    NonUnital.chainLevel k A A n ⟶ NonUnital.chainLevel k A A n :=
  ∑ z : HomotopyTriangle n, transgressionTerm k A D n z

/-- The all-degree upward Cartan operator is the transgression followed by native unit insertion. -/
def higherHomotopy (D : Derivation k A A) (n : ℕ) :
    NonUnital.chainLevel k A A n ⟶ NonUnital.chainLevel k A A (n + 1) :=
  -(transgression k A D n ≫ NonUnital.extraDegeneracy k A n)

/-- The finite sum retains every actual prefix term before unit insertion. -/
theorem higherHomotopy_expansion (D : Derivation k A A) (n : ℕ) :
    higherHomotopy k A D n =
      -∑ j : Fin n, ∑ r : Fin (j.val + 1),
        NonUnital.cyclicPowerMap k A n (-((j.val + 1 : ℕ) : ℤ)) ≫
          headDerivative k A D n ≫ NonUnital.cyclicPowerMap k A n (r.val : ℤ) ≫
            NonUnital.extraDegeneracy k A n := by
  simp only [higherHomotopy, transgression, Fintype.sum_sigma, transgressionTerm,
    sum_comp, Category.assoc]

/-- The empty higher homotopy is precisely the retained E0 component. -/
@[simp]
theorem higherHomotopy_zero (D : Derivation k A A) :
    higherHomotopy k A D 0 = homotopyZero k A D := by
  simp [higherHomotopy, transgression, homotopyZero]

/-- The first higher homotopy is the retained E1 component with the same signed rotation. -/
theorem higherHomotopy_one (D : Derivation k A A) :
    higherHomotopy k A D 1 = homotopyOne k A D := by
  have hres : ((-1 : ℤ) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by norm_num
  simp [higherHomotopy, transgression, transgressionTerm, homotopyOne,
    Fintype.sum_sigma, Fin.sum_univ_one, NonUnital.cyclicPowerMap, hres,
    TensorPower.consCyclicRepresentation_natCast, NonUnital.cyclicMap]

/-- The second higher homotopy is precisely the three retained E2 terms. -/
theorem higherHomotopy_two (D : Derivation k A A) :
    higherHomotopy k A D 2 = homotopyTwo k A D := by
  have hres₁ : ((-1 : ℤ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by norm_num
  have hres₂ : ((-2 : ℤ) : ZMod 3) = ((1 : ℕ) : ZMod 3) := by norm_num
  simp only [higherHomotopy, transgression, Fintype.sum_sigma, Fin.sum_univ_two,
    Fin.sum_univ_one, transgressionTerm, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    NonUnital.cyclicPowerMap_zero, Category.comp_id]
  simp only [NonUnital.cyclicPowerMap, hres₁, hres₂,
    TensorPower.consCyclicRepresentation_natCast, pow_one, pow_two, NonUnital.cyclicMap]
  simp only [homotopyTwo, ModuleCat.hom_comp, Module.End.mul_eq_comp, add_comp, neg_add_rev]
  abel

end ModuleCat.Algebra.Hochschild.Cartan
