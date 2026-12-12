/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PureStateGramConversion

open Matrix PhyslibExt.QuantumInfo.Channels.PureStateConversion
open scoped Matrix ComplexOrder

namespace PhyslibExtTest.QuantumInfo.PureStateGramConversion

/-- Computational basis of a qubit. -/
private abbrev Q := Fin 2

/-- A real, nonorthogonal superposition. -/
private noncomputable def w : Ket Q := ⟨![3 / 5, 4 / 5], by norm_num [Fin.sum_univ_two, norm_div]⟩

/-- The same ray as the first basis vector, with a different ket phase. -/
private noncomputable def phaseZero : Ket Q := ⟨![Complex.I, 0], by simp [Fin.sum_univ_two]⟩

/-- Prescribed outputs, with two labels for the same state. -/
private noncomputable def ys : Fin 3 → Ket Q := ![Ket.basis 0, Ket.basis 0, w]

/-- Two ket representatives of the same discarded state have different phases. -/
private noncomputable def cs : Fin 3 → Ket Q := ![Ket.basis 0, phaseZero, w]

example : ketGram cs 0 1 = Complex.I ∧ ketGram cs 1 0 = -Complex.I ∧
    ∃ Φ : CPTPMap (Q × Q) Q, ∀ i, Φ (MState.pure ((ys i) ⊗ᵠ (cs i))) = MState.pure (ys i) := by
  constructor
  · norm_num [ketGram_apply, cs, Ket.basis, phaseZero, Ket.apply, Fin.sum_univ_two]
  constructor
  · norm_num [ketGram_apply, cs, Ket.basis, phaseZero, Ket.apply, Fin.sum_univ_two]
  apply (exists_channel_iff _ _).mpr
  refine ⟨ketGram cs, Matrix.posSemidef_gram .., ?_, ?_⟩
  · intro i; rw [ketGram_apply]
    calc
      _ = ∑ a, (Complex.normSq (cs i a) : ℂ) := Finset.sum_congr rfl fun a _ ↦
        Complex.normSq_eq_conj_mul_self.symm
      _ = _ := by rw [← Complex.ofReal_sum, (cs i).normalized]; rfl
  · ext i j; simp only [ketGram_apply, hadamard_apply, Ket.apply, Ket.prod, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two]; ring

/-- Change the phase of just the second amplitude. -/
private noncomputable def imagKet (s : Bool) : Ket Q :=
  ⟨![3 / 5, (if s then Complex.I else -Complex.I) * (4 / 5)], by
    cases s <;> norm_num [Fin.sum_univ_two, norm_mul, norm_div]⟩

/-- The third ket is conjugated; the first two are real and remain fixed. -/
private noncomputable def triple (s : Bool) : Fin 3 → Ket Q := ![Ket.basis 0, w, imagKet s]

-- Entrywise complex conjugation preserves the moduli of all overlaps in this triple, but it
-- reverses a nonreal phase around the three labels. No single channel can implement it.
example : ¬∃ Φ : CPTPMap Q Q, ∀ i,
    Φ (MState.pure (triple true i)) = MState.pure (triple false i) := by
  intro h
  obtain ⟨C, hp, hd, g⟩ := (exists_channel_iff _ _).mp h
  have entry (i j : Fin 3) := congrFun₂ g i j
  have first (j : Fin 3) (hj : j = 1 ∨ j = 2) : C 0 j = 1 := by
    have e := entry 0 j
    obtain rfl | rfl := hj <;>
      norm_num [hadamard_apply, ketGram_apply, triple, w, imagKet, Ket.basis, Ket.apply,
        Fin.sum_univ_two] at e <;> exact e
  have c01 := first 1 (Or.inl rfl); have c02 := first 2 (Or.inr rfl)
  have rev (i j : Fin 3) : star (C i j) = C j i := congrFun₂ hp.isHermitian j i
  have c10 : C 1 0 = 1 := by rw [← rev, c01, star_one]
  have c20 : C 2 0 = 1 := by rw [← rev, c02, star_one]
  let t : Fin 3 → ℂ := ![1, -1, 0]
  have null : C *ᵥ t = 0 := hp.dotProduct_mulVec_zero_iff.mp (by
    simp [t, mulVec, dotProduct, Fin.sum_univ_three, c01, c10, hd])
  have c21 : C 2 1 = 1 := by
    have e := congrFun null 2
    simp [t, mulVec, dotProduct, Fin.sum_univ_three, c20] at e
    linear_combination -e
  have c12 : C 1 2 = 1 := by rw [← rev, c21, star_one]
  have e := congrArg Complex.im (entry 1 2)
  have conj_nat (n : ℕ) : (starRingEnd ℂ) (n : ℂ) = (n : ℂ) := map_natCast _ n
  norm_num [hadamard_apply, c12, ketGram_apply, triple, w, imagKet, Ket.apply,
    Fin.sum_univ_two, Complex.mul_im, Complex.mul_re,
    show (starRingEnd ℂ) 4 = 4 from conj_nat 4, show (starRingEnd ℂ) 5 = 5 from conj_nat 5] at e

end PhyslibExtTest.QuantumInfo.PureStateGramConversion
