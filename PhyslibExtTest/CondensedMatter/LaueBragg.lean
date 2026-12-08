/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.LaueBragg
public import Mathlib.Data.Fintype.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

public section

/-!
# Tests for the Laue–Bragg equivalence

Concrete uses of `PhyslibExt.Physics.laue_iff_bragg` on the simple cubic lattice.

## Main results

- `PhyslibExtTest.CondensedMatter.LaueBragg.gcd_single` : the index `(1, 0, 0)` is primitive.
- `PhyslibExtTest.CondensedMatter.LaueBragg.exists_bragg_of_laue` : Laue implies Bragg.
- `PhyslibExtTest.CondensedMatter.LaueBragg.exists_laue_of_bragg` : Bragg implies Laue.
- `PhyslibExtTest.CondensedMatter.LaueBragg.consequences` : matching witnesses give the order,
  bisection, reflection and spacing conclusions.
-/

namespace PhyslibExtTest.CondensedMatter.LaueBragg

open Real InnerProductGeometry

theorem gcd_single : Finset.univ.gcd (![1, 0, 0] : Fin 3 → ℤ) = 1 := by decide

theorem exists_bragg_of_laue {lam θ : ℝ} (hlam : 0 < lam)
    (k k' : EuclideanSpace ℝ (Fin 3))
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam) (hne : k' ≠ k)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ)
    (hlaue : (![2, 0, 0] : Fin 3 → ℤ) ≠ 0 ∧ k' - k =
      (2 * π) • (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector
        (![2, 0, 0] : Fin 3 → ℤ)) :
    ∃ (h₀ : Fin 3 → ℤ) (n : ℤ), Finset.univ.gcd h₀ = 1 ∧ 1 ≤ n ∧
      (∃ c : ℝ, 0 < c ∧ k' - k = c •
        (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector h₀) ∧
      2 * (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).interplanarSpacing h₀ *
        sin θ = (n : ℝ) * lam := by
  have hthm := PhyslibExt.Physics.laue_iff_bragg
    (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one)
    hlam k k' hk hk' hne hθ hangle
  exact hthm.1.mp ⟨(![2, 0, 0] : Fin 3 → ℤ), hlaue⟩

theorem exists_laue_of_bragg {lam θ : ℝ} (hlam : 0 < lam)
    (k k' : EuclideanSpace ℝ (Fin 3))
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam) (hne : k' ≠ k)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ)
    (hbragg : Finset.univ.gcd (![1, 0, 0] : Fin 3 → ℤ) = 1 ∧ 1 ≤ (2 : ℤ) ∧
      (∃ c : ℝ, 0 < c ∧ k' - k = c •
        (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector
          (![1, 0, 0] : Fin 3 → ℤ)) ∧
      2 * (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).interplanarSpacing
          (![1, 0, 0] : Fin 3 → ℤ) * sin θ = ((2 : ℤ) : ℝ) * lam) :
    ∃ h : Fin 3 → ℤ, h ≠ 0 ∧ k' - k = (2 * π) •
      (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector h := by
  have hthm := PhyslibExt.Physics.laue_iff_bragg
    (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one)
    hlam k k' hk hk' hne hθ hangle
  exact hthm.1.mpr ⟨(![1, 0, 0] : Fin 3 → ℤ), 2, hbragg⟩

theorem consequences {lam θ : ℝ} (hlam : 0 < lam)
    (k k' : EuclideanSpace ℝ (Fin 3))
    (hk : ‖k‖ = 2 * π / lam) (hk' : ‖k'‖ = 2 * π / lam) (hne : k' ≠ k)
    (hθ : 2 * θ ∈ Set.Ioc 0 π) (hangle : angle k k' = 2 * θ)
    (hlaue : (![2, 0, 0] : Fin 3 → ℤ) ≠ 0 ∧ k' - k =
      (2 * π) • (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector
        (![2, 0, 0] : Fin 3 → ℤ))
    (hbragg : Finset.univ.gcd (![1, 0, 0] : Fin 3 → ℤ) = 1 ∧ 1 ≤ (2 : ℤ) ∧
      (∃ c : ℝ, 0 < c ∧ k' - k = c •
        (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector
          (![1, 0, 0] : Fin 3 → ℤ)) ∧
      2 * (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).interplanarSpacing
          (![1, 0, 0] : Fin 3 → ℤ) * sin θ = ((2 : ℤ) : ℝ) * lam) :
    (![2, 0, 0] : Fin 3 → ℤ) = (2 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ) ∧
      angle (-k)
          ((Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector
            (![1, 0, 0] : Fin 3 → ℤ)) = π / 2 - θ ∧
      angle
          ((Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector
            (![1, 0, 0] : Fin 3 → ℤ)) k' = π / 2 - θ ∧
      (ℝ ∙ (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector
        (![1, 0, 0] : Fin 3 → ℤ))ᗮ.reflection k = k' ∧
      (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).interplanarSpacing
          ((2 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ)) =
        (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).interplanarSpacing
            (![1, 0, 0] : Fin 3 → ℤ) / ((2 : ℤ) : ℝ) ∧
      ((2 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ) ≠ 0 ∧ k' - k = (2 * π) •
          (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector
            ((2 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ))) ∧
      (2 * (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).interplanarSpacing
          ((2 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ)) * sin θ = lam) ∧
      (ℝ ∙ (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one).reciprocalVector
        ((2 : ℤ) • (![1, 0, 0] : Fin 3 → ℤ)))ᗮ.reflection k = k' := by
  have hthm := PhyslibExt.Physics.laue_iff_bragg
    (Crystallography.BravaisLattice.simpleCubic 1 zero_lt_one)
    hlam k k' hk hk' hne hθ hangle
  exact hthm.2 (![2, 0, 0] : Fin 3 → ℤ) (![1, 0, 0] : Fin 3 → ℤ) 2 hlaue hbragg

end PhyslibExtTest.CondensedMatter.LaueBragg
