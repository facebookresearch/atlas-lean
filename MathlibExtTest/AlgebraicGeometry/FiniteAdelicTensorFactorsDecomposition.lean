/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactorsDecomposition
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.NormNum

/-!
# Split and nonreduced tensor factors

Complex conjugation separates the two factors of `ℂ ⊗[ℝ] ℂ`. At the opposite extreme,
base change of a nontrivial finite purely inseparable field extension to itself produces a
nonzero nilpotent in an actual output factor.
-/

set_option autoImplicit false

namespace MathlibExtTest.AlgebraicGeometry.FiniteAdelicTensorFactorsDecomposition

open MathlibExt.AlgebraicGeometry.FiniteAdelicTensorFactors
open WantedExt.AlgebraicGeometry.FiniteAdelicTensorFactors
open scoped TensorProduct

-- Use the left scalar action throughout the tests, even when the two fields coincide.
private noncomputable def leftDecomposition {K E F : Type} [Field K] [Field E] [Field F]
    [Algebra K E] [Algebra K F] [FiniteDimensional K E] (D : Factorization K E F) :
    F ⊗[K] E ≃ₐ[F] ∀ i, D.factor i := by
  letI : Algebra F (E ⊗[K] F) := Algebra.TensorProduct.rightAlgebra
  exact (Algebra.TensorProduct.commRight K F E).trans D.decomposition

example : Fintype.card (completedTensorFactors ℝ ℂ ℂ).index = 2 := by
  classical
  let D := completedTensorFactors ℝ ℂ ℂ
  let f : ℂ ⊗[ℝ] ℂ →ₐ[ℝ] ℂ := Algebra.TensorProduct.lmul' ℝ
  let g := Algebra.TensorProduct.productMap (AlgHom.id ℝ ℂ) Complex.conjAe.toAlgHom
  let x := Complex.I ⊗ₜ[ℝ] (1 : ℂ) - (1 : ℂ) ⊗ₜ[ℝ] Complex.I
  let p : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker f, RingHom.ker_isPrime f⟩
  let q : PrimeSpectrum (ℂ ⊗[ℝ] ℂ) := ⟨RingHom.ker g, RingHom.ker_isPrime g⟩
  have hp : x ∈ p.asIdeal := by
    change f x = 0
    simp [f, x]
  have hq : x ∉ q.asIdeal := by
    change g x ≠ 0
    intro h
    have hi := congrArg Complex.im h
    norm_num [g, x, Complex.conjAe] at hi
  have hcard : 1 < Fintype.card D.index :=
    Fintype.one_lt_card_iff.mpr ⟨p, q, fun h ↦ hq (h ▸ hp)⟩
  refine le_antisymm ?_ hcard
  calc
    Fintype.card D.index = ∑ _ : D.index, 1 := by simp
    _ ≤ ∑ i, Module.finrank ℂ (D.factor i) := Finset.sum_le_sum fun _ _ ↦ Module.finrank_pos
    _ = Module.finrank ℂ (ℂ ⊗[ℝ] ℂ) := by
      rw [← Module.finrank_pi_fintype]
      exact (leftDecomposition D).toLinearEquiv.finrank_eq.symm
    _ = 2 := Module.finrank_baseChange.trans Complex.finrank_real_complex

example (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
    [IsPurelyInseparable K E] (hdeg : 1 < Module.finrank K E) :
    let D := completedTensorFactors K E E
    ∃ (i : D.index) (z : D.factor i), z ≠ 0 ∧ IsNilpotent z := by
  classical
  let D := completedTensorFactors K E E
  let μ : E ⊗[K] E →ₐ[E] E := Algebra.TensorProduct.lmul'' K
  have hinj : ¬ Function.Injective μ := by
    intro h
    have hle := LinearMap.finrank_le_finrank_of_injective (f := μ.toLinearMap) h
    rw [Module.finrank_baseChange, Module.finrank_self] at hle
    exact hdeg.not_ge hle
  rw [injective_iff_map_eq_zero μ] at hinj
  obtain ⟨x, h⟩ := Classical.not_forall.mp hinj
  obtain ⟨hx, hx0⟩ := not_imp.mp h
  obtain ⟨n, hn, r, hr⟩ := IsPurelyInseparable.exists_pow_mem_range_tensorProduct x
  have hr0 : r = 0 := calc
    r = μ (algebraMap E (E ⊗[K] E) r) := (μ.commutes r).symm
    _ = μ (x ^ n) := congrArg μ hr
    _ = 0 := by rw [map_pow, hx, zero_pow hn.ne']
  have hpow : x ^ n = 0 := by simpa [hr0] using hr.symm
  let e := leftDecomposition D
  obtain ⟨i, hi⟩ : ∃ i, e x i ≠ 0 := by
    by_contra! h
    apply hx0
    apply e.injective
    rw [map_zero]
    exact funext h
  refine ⟨i, e x i, hi, n, ?_⟩
  simpa using congrFun (congrArg e hpow) i

end MathlibExtTest.AlgebraicGeometry.FiniteAdelicTensorFactorsDecomposition
