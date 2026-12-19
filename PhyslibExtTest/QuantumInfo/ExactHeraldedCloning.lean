/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ExactHeraldedCloning
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

noncomputable section

open HeraldedCloning Complex WithLp Matrix
open scoped InnerProductSpace Matrix

namespace ExactHeraldedCloningExamples

/-- Local qubit basis labels. -/
private abbrev Q := Fin 2
/-- Basis words of the two-clone output. -/
private abbrev Out := Fin 2 → Q
local notation "E" => EuclideanSpace ℂ

/-- The second possible input has nonreal overlap $3i/5$ with the first basis ket. -/
private def tilted : Ket Q := ⟨![(3/5 : ℂ)*I, 4/5], by
  norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]⟩

private lemma overlap : Braket.dot (Ket.basis 0 : Ket Q) tilted = (3/5 : ℂ)*I := by
  change ∑ i, star ((Ket.basis 0 : Ket Q) i) * tilted i = _
  norm_num [Fin.sum_univ_two, Ket.basis, tilted, Ket.apply]

-- Two-to-three cloning with a nonreal overlap: the optimum uses the modulus, not the
-- overlap's real part or its square. The successful operator may use the relative phase.
example : ∃ I : Instrument (Fin 2 → Q) (Fin 3 → Q), I.g = 1 ∧
    I.ExactOn (copies 2 (Ket.basis 0)) (copies 3 (Ket.basis 0)) (40/49) ∧
    I.ExactOn (copies 2 tilted) (copies 3 tilted) (40/49) := by
  have h := (optimal_cloning (Ket.basis 0 : Ket Q) tilted (m := 2) (n := 3)
    (by decide) (by decide) (by rw [overlap]; norm_num)).2
  norm_num [overlap] at h; exact h

/-- A rank-one Kraus map: read one input component and prepare two copies of the tilted ket. -/
private def detect (i : Q) : E Q →ₗ[ℂ] E Out where
  toFun u := u i • copies 2 tilted
  map_add' u v := by change (u i + v i) • _ = _; rw [add_smul]
  map_smul' c u := by change (c*u i) • _ = c • (u i • _); rw [mul_smul]

/-- A deliberately asymmetric herald: input bit one succeeds and input bit zero fails. -/
private def selective : Instrument Q Out where
  g := 1
  f := 1
  good _ := detect 1
  bad _ := detect 0
  complete u v := by
    simp only [Fintype.sum_unique]
    change inner ℂ (u 1 • copies 2 tilted) (v 1 • copies 2 tilted) +
      inner ℂ (u 0 • copies 2 tilted) (v 0 • copies 2 tilted) = _
    have ht : inner ℂ (copies 2 tilted) (copies 2 tilted) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (copies_overlap 2 tilted tilted).1]; norm_num
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, ht,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, mul_one, RCLike.star_def]; ring

-- This instrument does not promise equal conditional probabilities: it has zero successful
-- density on |0⟩ and exactly 16/25 times the required two-copy projector on the other input.
example : selective.ExactOn (toLp 2 ((Ket.basis 0 : Ket Q) : Q → ℂ))
      (copies 2 (Ket.basis 0)) 0 ∧
    selective.ExactOn (toLp 2 (tilted : Q → ℂ)) (copies 2 tilted) (16/25) := by
  let : Unique (Fin selective.g) := (inferInstance : Unique (Fin 1))
  constructor
  · unfold Instrument.ExactOn; rw [Fintype.sum_unique]; ext i j
    change (((Ket.basis 0 : Ket Q) 1) * copies 2 tilted i) *
      star (((Ket.basis 0 : Ket Q) 1) * copies 2 tilted j) = _
    norm_num [Ket.basis, Ket.apply]
  · unfold Instrument.ExactOn; rw [Fintype.sum_unique]; ext i j
    change (tilted 1 * copies 2 tilted i) * star (tilted 1 * copies 2 tilted j) =
      ((16/25 : ℝ) : ℂ) * (copies 2 tilted i * star (copies 2 tilted j))
    have ht : tilted 1 = 4/5 := rfl
    rw [ht, star_mul]; norm_num [map_ofNat]; ring

-- No exact one-to-two cloner for this pair can succeed certainly on the first input,
-- irrespective of the probability it claims on the second.
example (I : Instrument (Fin 1 → Q) Out) (q : ℝ)
    (ha : I.ExactOn (copies 1 (Ket.basis 0)) (copies 2 (Ket.basis 0)) 1)
    (hb : I.ExactOn (copies 1 tilted) (copies 2 tilted) q) : False := by
  let a : Ket Q := Ket.basis 0
  have ua := fun n ↦ (copies_overlap n a a).1
  have ub := fun n ↦ (copies_overlap n tilted tilted).1
  have hx := overlap_constraint I (ua 1) (ub 1) (ua 2) (ub 2) ha hb
  have hf := (I.flag_weights (ub 1) (ub 2) hb).2
  have hq : 0 ≤ 1-q := hf ▸ Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)
  have hroot : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  rw [(copies_overlap 1 a tilted).2, (copies_overlap 2 a tilted).2] at hx
  dsimp only [a] at hx; norm_num [overlap, norm_pow] at hx; linarith

-- Orthogonal inputs have a heralded instrument that makes three perfect copies with certainty.
example : ∃ I : Instrument (Fin 1 → Q) (Fin 3 → Q), I.g = 1 ∧
    I.ExactOn (copies 1 (Ket.basis 0)) (copies 3 (Ket.basis 0)) 1 ∧
    I.ExactOn (copies 1 (Ket.basis 1)) (copies 3 (Ket.basis 1)) 1 := by
  have hz : Braket.dot (Ket.basis 0 : Ket Q) (Ket.basis 1 : Ket Q) = 0 := by
    change ∑ i, star ((Ket.basis 0 : Ket Q) i) * (Ket.basis 1 : Ket Q) i = _
    norm_num [Fin.sum_univ_two, Ket.basis, Ket.apply]
  have h := (optimal_cloning (Ket.basis 0 : Ket Q) (Ket.basis 1) (m := 1) (n := 3)
    (by decide) (by decide) (by rw [hz]; norm_num)).2
  simpa only [hz, norm_zero, zero_pow (by decide : 1 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    sub_zero, div_one] using h

end ExactHeraldedCloningExamples
