/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Defs

/-!
# The fifteen theorem: basic facts about `qf` and `Reps`

The bilinear form `bil G x y = ∑ i, ∑ j, G i j * x i * y j` attached to an integer matrix, and
the elementary operations on represented values used by the escalation argument.

## Main results

* `qf_eq_toQuadraticForm'`, `bil_eq_toLinearMap₂'`: `qf G` and `bil G` are Mathlib's
  `G.toQuadraticForm'` and `Matrix.toLinearMap₂' ℤ G`.
* `Reps.of_transpose_mul_mul`: whatever `Mᵀ * G * M` represents, `G` represents.
* `Reps.sq_mul`: if `G` represents `m`, it represents `c ^ 2 * m`.
* `Reps.blockDiag1`: if `T` represents `a`, then `T ⊕ ⟨d⟩` represents `a + d * c ^ 2`.
* `bil_sq_le`: the Cauchy–Schwarz inequality for a symmetric form taking no negative value.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

open Matrix

variable {k l : ℕ}

/-- The bilinear form `(x, y) ↦ ∑ i, ∑ j, G i j * x i * y j` of an integer matrix `G`. -/
def bil (G : Matrix (Fin k) (Fin k) ℤ) (x y : Fin k → ℤ) : ℤ :=
  ∑ i, ∑ j, G i j * x i * y j

theorem qf_eq_bil (G : Matrix (Fin k) (Fin k) ℤ) (x : Fin k → ℤ) : qf G x = bil G x x := rfl

theorem bil_eq_dotProduct (G : Matrix (Fin k) (Fin k) ℤ) (x y : Fin k → ℤ) :
    bil G x y = x ⬝ᵥ (G *ᵥ y) := by
  simp only [bil, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem qf_eq_dotProduct (G : Matrix (Fin k) (Fin k) ℤ) (x : Fin k → ℤ) :
    qf G x = x ⬝ᵥ (G *ᵥ x) :=
  bil_eq_dotProduct G x x

/-- `bil G` is the bilinear map `Matrix.toLinearMap₂' ℤ G` of Mathlib. -/
theorem bil_eq_toLinearMap₂' (G : Matrix (Fin k) (Fin k) ℤ) (x y : Fin k → ℤ) :
    bil G x y = Matrix.toLinearMap₂' ℤ G x y := by
  rw [bil_eq_dotProduct, Matrix.toLinearMap₂'_apply']

/-- `qf G` is the quadratic form `G.toQuadraticForm'` of Mathlib. -/
theorem qf_eq_toQuadraticForm' (G : Matrix (Fin k) (Fin k) ℤ) (x : Fin k → ℤ) :
    qf G x = G.toQuadraticForm' x := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, ← bil_eq_toLinearMap₂',
    qf_eq_bil]

theorem reps_zero (G : Matrix (Fin k) (Fin k) ℤ) : Reps G 0 :=
  ⟨0, by simp [qf]⟩

/-- The form of a diagonal ternary matrix. -/
theorem qf_diag3 (a b c : ℤ) (x : Fin 3 → ℤ) :
    qf (ofList 3 [[a, 0, 0], [0, b, 0], [0, 0, c]]) x =
      a * x 0 ^ 2 + b * x 1 ^ 2 + c * x 2 ^ 2 := by
  simp [qf, ofList, Fin.sum_univ_three]
  ring

/-- The form of a diagonal ternary matrix at an explicit vector. -/
theorem qf_diag3_vec (a b c x y z : ℤ) :
    qf (ofList 3 [[a, 0, 0], [0, b, 0], [0, 0, c]]) ![x, y, z] =
      a * x ^ 2 + b * y ^ 2 + c * z ^ 2 :=
  qf_diag3 a b c ![x, y, z]

theorem reps_diag3 {a b c m : ℤ} (x y z : ℤ) (h : a * x ^ 2 + b * y ^ 2 + c * z ^ 2 = m) :
    Reps (ofList 3 [[a, 0, 0], [0, b, 0], [0, 0, c]]) m :=
  ⟨![x, y, z], by rw [qf_diag3_vec, h]⟩

/-- A representation by a ternary form, written with an explicit vector. -/
theorem reps_three_iff {G : Matrix (Fin 3) (Fin 3) ℤ} {m : ℤ} :
    Reps G m ↔ ∃ a b c : ℤ, qf G ![a, b, c] = m := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x 0, x 1, x 2, ?_⟩
    have : x = ![x 0, x 1, x 2] := by
      funext i; fin_cases i <;> rfl
    rwa [← this]
  · rintro ⟨a, b, c, h⟩
    exact ⟨_, h⟩

/-- The bilinear form of `Mᵀ * G * M` is that of `G` on the images under `M`. -/
theorem bil_transpose_mul_mul (G : Matrix (Fin k) (Fin k) ℤ) (M : Matrix (Fin k) (Fin l) ℤ)
    (x y : Fin l → ℤ) : bil (Mᵀ * G * M) x y = bil G (M *ᵥ x) (M *ᵥ y) := by
  rw [bil_eq_dotProduct, bil_eq_dotProduct, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, vecMul_transpose]

theorem qf_transpose_mul_mul (G : Matrix (Fin k) (Fin k) ℤ) (M : Matrix (Fin k) (Fin l) ℤ)
    (x : Fin l → ℤ) : qf (Mᵀ * G * M) x = qf G (M *ᵥ x) :=
  bil_transpose_mul_mul G M x x

/-- Transport along an integer matrix: whatever `Mᵀ * G * M` represents, `G` represents. -/
theorem Reps.of_transpose_mul_mul {G : Matrix (Fin k) (Fin k) ℤ} {M : Matrix (Fin k) (Fin l) ℤ}
    {m : ℤ} (h : Reps (Mᵀ * G * M) m) : Reps G m := by
  obtain ⟨x, hx⟩ := h
  exact ⟨M *ᵥ x, by rw [← qf_transpose_mul_mul, hx]⟩

theorem qf_smul (G : Matrix (Fin k) (Fin k) ℤ) (c : ℤ) (x : Fin k → ℤ) :
    qf G (c • x) = c ^ 2 * qf G x := by
  simp only [qf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Scaling: if `G` represents `m`, it represents `c ^ 2 * m`. -/
theorem Reps.sq_mul {G : Matrix (Fin k) (Fin k) ℤ} {m : ℤ} (h : Reps G m) (c : ℤ) :
    Reps G (c ^ 2 * m) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨c • x, by rw [qf_smul, hx]⟩

/-- A number that `p ^ 2` does not divide is outside `InExc p k bad` as soon as its residue
modulo `p ^ k` is not in `bad`. -/
theorem not_inExc_of_mod {p k : ℕ} {bad : List ℕ} {n : ℕ} (hp : ¬ p ^ 2 ∣ n)
    (hb : n % p ^ k ∉ bad) : ¬ InExc p k bad n := by
  rintro ⟨a, c, rfl, hc, hcb⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [mul_zero, pow_zero, one_mul] at hb
    exact hb hcb
  · exact hp (Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) c)

/-- The orthogonal sum of the form of `T` with the one-dimensional form `d y ^ 2`. -/
def blockDiag1 (T : Matrix (Fin k) (Fin k) ℤ) (d : ℤ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  Matrix.of fun i j =>
    Fin.lastCases (Fin.lastCases d (fun _ => 0) j) (fun i' => Fin.lastCases 0 (T i') j) i

theorem qf_blockDiag1 (T : Matrix (Fin k) (Fin k) ℤ) (d : ℤ) (x : Fin k → ℤ) (y : ℤ) :
    qf (blockDiag1 T d) (Fin.snoc x y) = qf T x + d * y ^ 2 := by
  simp [qf, blockDiag1, Fin.sum_univ_castSucc]
  ring

/-- A matrix whose leading `k × k` block is `T`, whose last diagonal entry is `d`, and whose other
entries in the last row and column vanish, is `blockDiag1 T d`. -/
theorem eq_blockDiag1 {M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} {T : Matrix (Fin k) (Fin k) ℤ}
    {d : ℤ} (hT : ∀ i j : Fin k, M i.castSucc j.castSucc = T i j)
    (hr : ∀ i : Fin k, M i.castSucc (Fin.last k) = 0)
    (hc : ∀ j : Fin k, M (Fin.last k) j.castSucc = 0) (hd : M (Fin.last k) (Fin.last k) = d) :
    M = blockDiag1 T d := by
  ext i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j <;>
    simp [blockDiag1, hT, hr, hc, hd]

/-- If `T` represents `a`, then `T ⊕ ⟨d⟩` represents `a + d * c ^ 2`. -/
theorem Reps.blockDiag1 {T : Matrix (Fin k) (Fin k) ℤ} {a : ℤ} (h : Reps T a) (d c : ℤ) :
    Reps (blockDiag1 T d) (a + d * c ^ 2) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨Fin.snoc x c, by rw [qf_blockDiag1, hx]⟩

theorem bil_comm {G : Matrix (Fin k) (Fin k) ℤ} (hG : G.IsSymm) (x y : Fin k → ℤ) :
    bil G x y = bil G y x := by
  unfold bil
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hG.apply i j]
  ring

theorem bil_smul_smul (G : Matrix (Fin k) (Fin k) ℤ) (c d : ℤ) (x y : Fin k → ℤ) :
    bil G (c • x) (d • y) = c * d * bil G x y := by
  simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem bil_smul_left (G : Matrix (Fin k) (Fin k) ℤ) (c : ℤ) (x y : Fin k → ℤ) :
    bil G (c • x) y = c * bil G x y := by
  simpa using bil_smul_smul G c 1 x y

theorem qf_add_smul {G : Matrix (Fin k) (Fin k) ℤ} (hG : G.IsSymm) (c d : ℤ) (x y : Fin k → ℤ) :
    qf G (c • x + d • y) = c ^ 2 * qf G x + 2 * c * d * bil G x y + d ^ 2 * qf G y := by
  have h := bil_comm hG y x
  simp only [qf_eq_dotProduct, bil_eq_dotProduct] at h ⊢
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, h]
  ring

/-- **Cauchy–Schwarz** for a symmetric integer form taking no negative value. -/
theorem bil_sq_le {G : Matrix (Fin k) (Fin k) ℤ} (hG : G.IsSymm) (hpos : ∀ x, 0 ≤ qf G x)
    (x y : Fin k → ℤ) : bil G x y ^ 2 ≤ qf G x * qf G y := by
  have h1 := hpos (qf G y • x + (-bil G x y) • y)
  have h2 := hpos (bil G x y • x + (-qf G x) • y)
  have h3 := hpos ((1 : ℤ) • x + (-bil G x y) • y)
  rw [qf_add_smul hG] at h1 h2 h3
  have hx := hpos x
  have hy := hpos y
  nlinarith [sq_nonneg (bil G x y)]

/-- A positive definite integer matrix takes no negative value. -/
theorem qf_nonneg_of_posDef {G : Matrix (Fin k) (Fin k) ℤ} (hG : G.PosDef) (x : Fin k → ℤ) :
    0 ≤ qf G x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [qf]
  · have := hG.dotProduct_mulVec_pos hx
    rw [qf_eq_dotProduct]
    simpa using this.le

end MathlibExt.NumberTheory.FifteenTheorem
