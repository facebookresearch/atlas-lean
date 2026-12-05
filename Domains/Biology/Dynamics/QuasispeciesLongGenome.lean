/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerronSimplex
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Long-genome limit of Eigen's quasispecies model

Draft: finite model.
-/

@[expose] public section

open Filter Topology
open scoped Matrix

namespace Domains.Biology.Dynamics.QuasispeciesLongGenome

/-! ### The finite model -/

/-- **Class mutation matrix of Eigen's quasispecies model.** For an alphabet size `κ`, a genome
length `ℓ` and a real `q`, put `p = q / (κ - 1)`, with `q / 0` read as `0`. The entry for classes
`i, k ∈ {0, …, ℓ}` is `M(i, k) = ∑ C(i, b) pᵇ (1 - p)^(i - b) C(ℓ - i, c) qᶜ (1 - q)^(ℓ - i - c)`,
the sum over the pairs `0 ≤ b ≤ i`, `0 ≤ c ≤ ℓ - i` with `i - b + c = k`. -/
noncomputable def mutationMatrix (κ ℓ : ℕ) (q : ℝ) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ :=
  Matrix.of fun i k => ∑ b ∈ Finset.range ((i : ℕ) + 1), ∑ c ∈ Finset.range (ℓ - i + 1),
    if (i : ℕ) - b + c = k then
      ((i : ℕ).choose b * (q / ((κ : ℝ) - 1)) ^ b * (1 - q / ((κ : ℝ) - 1)) ^ ((i : ℕ) - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c))
    else 0

/-- **Eigen's quasispecies vector field.** For fitnesses `f`, a matrix `M` on the classes
`{0, …, ℓ}` and a vector `x`, the `k`-th entry is `∑ᵢ xᵢ f(i) M(i, k) - xₖ ∑ᵢ xᵢ f(i)`. -/
def eigenField {ℓ : ℕ} (f : Fin (ℓ + 1) → ℝ) (M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ)
    (x : Fin (ℓ + 1) → ℝ) (k : Fin (ℓ + 1)) : ℝ :=
  ∑ i, x i * f i * M i k - x k * ∑ i, x i * f i

variable {κ ℓ : ℕ} {q : ℝ}

-- The binomial weights `C(n, b) pᵇ (1 - p)^(n - b)` sum to one, for every real `p`.
private theorem sum_binomial_weights (n : ℕ) (p : ℝ) :
    ∑ b ∈ Finset.range (n + 1), (n.choose b * p ^ b * (1 - p) ^ (n - b) : ℝ) = 1 := by
  calc ∑ b ∈ Finset.range (n + 1), (n.choose b * p ^ b * (1 - p) ^ (n - b) : ℝ)
      = ∑ b ∈ Finset.range (n + 1), p ^ b * (1 - p) ^ (n - b) * n.choose b :=
        Finset.sum_congr rfl fun b _ => by ring
    _ = (p + (1 - p)) ^ n := (add_pow _ _ _).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

-- Rows of the class mutation matrix sum to one, for all real parameters.
private theorem sum_mutationMatrix (κ ℓ : ℕ) (q : ℝ) (i : Fin (ℓ + 1)) :
    ∑ k, mutationMatrix κ ℓ q i k = 1 := by
  set p : ℝ := q / ((κ : ℝ) - 1)
  simp only [mutationMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ b ∈ Finset.range ((i : ℕ) + 1),
      ∑ k : Fin (ℓ + 1), ∑ c ∈ Finset.range (ℓ - i + 1),
        (if (i : ℕ) - b + c = k then
          ((i : ℕ).choose b * p ^ b * (1 - p) ^ ((i : ℕ) - b)) *
            ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) else 0) =
      ((i : ℕ).choose b * p ^ b * (1 - p) ^ ((i : ℕ) - b)) *
        ∑ c ∈ Finset.range (ℓ - i + 1), ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) := by
    intro b hb
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => if (i : ℕ) - b + c = k then
      ((i : ℕ).choose b * p ^ b * (1 - p) ^ ((i : ℕ) - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) else 0), Finset.sum_ite_eq]
    have hlt : (i : ℕ) - b + c ∈ Finset.range (ℓ + 1) := by
      have := Finset.mem_range.1 hb
      have := Finset.mem_range.1 hc
      have := i.isLt
      rw [Finset.mem_range]
      omega
    simp only [hlt, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_binomial_weights, sum_binomial_weights,
    one_mul]

-- Every summand of a mutation matrix entry is nonnegative for `κ ≥ 2` and `0 ≤ q ≤ 1`.
private theorem mutation_term_nonneg (hκ : 2 ≤ κ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i b c : ℕ) :
    0 ≤ ((i.choose b * (q / ((κ : ℝ) - 1)) ^ b * (1 - q / ((κ : ℝ) - 1)) ^ (i - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) : ℝ) := by
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  have hp0 : 0 ≤ q / ((κ : ℝ) - 1) := div_nonneg hq0 (by linarith)
  have hp1 : q / ((κ : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1 : 0 ≤ 1 - q / ((κ : ℝ) - 1) := by linarith
  have h2 : 0 ≤ 1 - q := by linarith
  positivity


-- Every summand of an entry with `b ≤ i` and `c ≤ ℓ - i` is positive for `κ ≥ 2`, `0 < q < 1`.
private theorem mutation_term_pos (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1) {i b c : ℕ}
    (hb : b ≤ i) (hc : c ≤ ℓ - i) :
    0 < ((i.choose b * (q / ((κ : ℝ) - 1)) ^ b * (1 - q / ((κ : ℝ) - 1)) ^ (i - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) : ℝ) := by
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  have hp0 : 0 < q / ((κ : ℝ) - 1) := div_pos hq0 (by linarith)
  have hp1 : q / ((κ : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h1 : 0 < 1 - q / ((κ : ℝ) - 1) := by linarith
  have h2 : 0 < 1 - q := by linarith
  have hcb : (0 : ℝ) < i.choose b := by exact_mod_cast Nat.choose_pos hb
  have hcc : (0 : ℝ) < (ℓ - i).choose c := by exact_mod_cast Nat.choose_pos hc
  positivity

-- For `κ ≥ 2` and `0 < q < 1` every entry of the class mutation matrix is positive.
private theorem mutationMatrix_pos (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1)
    (i k : Fin (ℓ + 1)) : 0 < mutationMatrix κ ℓ q i k := by
  obtain ⟨b, c, hb, hc, hbc⟩ : ∃ b c : ℕ, b ≤ i ∧ c ≤ ℓ - i ∧ (i : ℕ) - b + c = k := by
    have := k.isLt
    have := i.isLt
    by_cases h : (k : ℕ) ≤ i
    · exact ⟨i - k, 0, Nat.sub_le _ _, Nat.zero_le _, by omega⟩
    · exact ⟨0, k - i, Nat.zero_le _, by omega, by omega⟩
  have hnn : ∀ b' c' : ℕ, 0 ≤ (if (i : ℕ) - b' + c' = k then
      (((i : ℕ).choose b' * (q / ((κ : ℝ) - 1)) ^ b' * (1 - q / ((κ : ℝ) - 1)) ^ ((i : ℕ) - b')) *
        ((ℓ - i).choose c' * q ^ c' * (1 - q) ^ (ℓ - i - c')) : ℝ) else 0) := by
    intro b' c'
    split_ifs
    · exact mutation_term_nonneg hκ hq0.le hq1.le _ _ _
    · exact le_rfl
  simp only [mutationMatrix, Matrix.of_apply]
  refine Finset.sum_pos' (fun b' _ => Finset.sum_nonneg fun c' _ => hnn b' c')
    ⟨b, Finset.mem_range.2 (by omega), ?_⟩
  refine Finset.sum_pos' (fun c' _ => hnn b c') ⟨c, Finset.mem_range.2 (by omega), ?_⟩
  simp only [hbc, ↓reduceIte]
  exact mutation_term_pos hκ hq0 hq1 hb hc

-- Without mutation (`q = 0`) the class mutation matrix is the identity.
private theorem mutationMatrix_zero (κ ℓ : ℕ) : mutationMatrix κ ℓ 0 = 1 := by
  ext i k
  simp only [mutationMatrix, Matrix.of_apply, zero_div, Matrix.one_apply]
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp [Fin.ext_iff]
  · intro c _ hc
    simp [hc]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [hb]
  · simp

-- When the rows of `M` sum to one, `∑ₖ (xᵀ diag(f) M)ₖ = ∑ᵢ xᵢ f(i)`.
private theorem sum_vecMul_diagonal_mul {f : Fin (ℓ + 1) → ℝ}
    {M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ} (hM : ∀ i, ∑ k, M i k = 1)
    (x : Fin (ℓ + 1) → ℝ) : ∑ k, (x ᵥ* (Matrix.diagonal f * M)) k = ∑ i, x i * f i := by
  simp only [Matrix.vecMul, dotProduct, Matrix.diagonal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one (x i * f i), ← hM i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

-- When the rows of `M` sum to one, Eigen's field is the normalized linear flow of
-- `W = diag(f) M`.
private theorem eigenField_eq_vecMul_sub {f : Fin (ℓ + 1) → ℝ}
    {M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ} (hM : ∀ i, ∑ k, M i k = 1)
    (x : Fin (ℓ + 1) → ℝ) :
    eigenField f M x = x ᵥ* (Matrix.diagonal f * M) -
      (∑ k, (x ᵥ* (Matrix.diagonal f * M)) k) • x := by
  rw [sum_vecMul_diagonal_mul hM]
  funext k
  simp only [eigenField, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
    Matrix.diagonal_mul]
  ring_nf

-- The Perron data of `W = diag(f) M` for `κ ≥ 2`, `0 < q < 1` and positive fitnesses.
private theorem exists_perron_fitnessMatrix (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1)
    {f : Fin (ℓ + 1) → ℝ} (hf : ∀ i, 0 < f i) :
    (∀ i k, 0 < (Matrix.diagonal f * mutationMatrix κ ℓ q) i k) ∧
    ∃ (r : ℝ) (u : Fin (ℓ + 1) → ℝ), (∀ i, 0 < u i) ∧
      u ᵥ* (Matrix.diagonal f * mutationMatrix κ ℓ q) = r • u := by
  have hWpos : ∀ i k, 0 < (Matrix.diagonal f * mutationMatrix κ ℓ q) i k := fun i k => by
    rw [Matrix.diagonal_mul]
    exact mul_pos (hf i) (mutationMatrix_pos hκ hq0 hq1 i k)
  obtain ⟨r, u, -, hu, -, -, huW⟩ :=
    (MetaMathlibExt.Matrix.isSupportIrreducible_of_pos hWpos).exists_perron
      fun i j _ => (hWpos i j).le
  exact ⟨hWpos, r, u, hu, huW⟩

/-- **Eigen's finite quasispecies model.** Let `κ ≥ 2`, `0 < q < 1` and let `f` be positive
fitnesses on the classes `{0, …, ℓ}`; let `M` be the class mutation matrix and `W = diag(f) M`,
so `W(i, k) = f(i) M(i, k)`. Then every entry of `W` is positive, and there is a vector `x*`
such that:
* `x*` has nonnegative entries summing to one and is a zero of Eigen's vector field
  `x ↦ (∑ᵢ xᵢ f(i) M(i, k) - xₖ ∑ᵢ xᵢ f(i))ₖ`, and it is the only such vector;
* `x*` has positive entries and is a left eigenvector of `W` for the mean fitness
  `φ* = ∑ᵢ x*ᵢ f(i)`, and `φ*` is the Perron root of `W`: a complex eigenvalue of `W` with
  `|μ| ≤ φ*` for every complex eigenvalue `μ` of `W`;
* every `x : ℝ → ℝ^{ℓ+1}` with `x'(t)` equal to Eigen's vector field at `x(t)` for every
  `t ≥ 0`, whose initial value has nonnegative entries summing to one, satisfies `x(t) → x*` as
  `t → ∞`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, Bull. Math. Biol. 80
(2018) 1689–1712, Section 2, Proposition 2.1 and the remark after it. -/
theorem eigen_finite_model (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1) {f : Fin (ℓ + 1) → ℝ}
    (hf : ∀ i, 0 < f i) :
    (∀ i k, 0 < (Matrix.diagonal f * mutationMatrix κ ℓ q) i k) ∧
    ∃ xs : Fin (ℓ + 1) → ℝ,
      ((∀ i, 0 ≤ xs i) ∧ ∑ i, xs i = 1 ∧ eigenField f (mutationMatrix κ ℓ q) xs = 0) ∧
      (∀ y : Fin (ℓ + 1) → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
        eigenField f (mutationMatrix κ ℓ q) y = 0 → y = xs) ∧
      (∀ i, 0 < xs i) ∧
      xs ᵥ* (Matrix.diagonal f * mutationMatrix κ ℓ q) = (∑ i, xs i * f i) • xs ∧
      ((∑ i, xs i * f i : ℝ) : ℂ) ∈
        spectrum ℂ ((Matrix.diagonal f * mutationMatrix κ ℓ q).map (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Matrix.diagonal f * mutationMatrix κ ℓ q).map (algebraMap ℝ ℂ)),
        ‖μ‖ ≤ ∑ i, xs i * f i) ∧
      ∀ x : ℝ → Fin (ℓ + 1) → ℝ,
        (∀ t, 0 ≤ t → HasDerivAt x (eigenField f (mutationMatrix κ ℓ q) (x t)) t) →
        (∀ i, 0 ≤ x 0 i) → ∑ i, x 0 i = 1 → Tendsto x atTop (𝓝 xs) := by
  classical
  set W := Matrix.diagonal f * mutationMatrix κ ℓ q with hW_def
  obtain ⟨hWpos, r, u, hu, huW⟩ := exists_perron_fitnessMatrix hκ hq0 hq1 hf
  have hirr := MetaMathlibExt.Matrix.isSupportIrreducible_of_pos hWpos
  have hMetz : ∀ i j, i ≠ j → 0 ≤ W i j := fun i j _ => (hWpos i j).le
  have hM1 := sum_mutationMatrix κ ℓ q
  have hsu : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  set xs : Fin (ℓ + 1) → ℝ := (∑ i, u i)⁻¹ • u with hxs_def
  have hxs_pos : ∀ i, 0 < xs i := fun i => mul_pos (inv_pos.2 hsu) (hu i)
  have hxs1 : ∑ i, xs i = 1 := by
    simp [hxs_def, ← Finset.mul_sum, inv_mul_cancel₀ hsu.ne']
  have hxsW : xs ᵥ* W = r • xs := by
    rw [hxs_def, Matrix.smul_vecMul, huW, smul_comm]
  have hsumW : ∑ k, (xs ᵥ* W) k = r := by
    rw [hxsW]
    simp [← Finset.mul_sum, hxs1]
  have hphi : ∑ i, xs i * f i = r := by
    rw [← sum_vecMul_diagonal_mul hM1, ← hW_def, hsumW]
  have hstat : eigenField f (mutationMatrix κ ℓ q) xs = 0 := by
    rw [eigenField_eq_vecMul_sub hM1, ← hW_def, hsumW, hxsW, sub_self]
  have hA : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos fun i j => (hWpos i j).le]
    exact fun i j => ⟨1, one_pos, by simpa using hWpos i j⟩
  have hspec := MetaMathlibExt.Matrix.norm_le_of_mem_spectrum_of_vecMul_eq_smul hA hu huW
  refine ⟨hWpos, xs, ⟨fun i => (hxs_pos i).le, hxs1, hstat⟩, ?_, hxs_pos, ?_, ?_, ?_, ?_⟩
  · intro y hy0 hy1 hy
    rw [eigenField_eq_vecMul_sub hM1, sub_eq_zero] at hy
    rw [(hirr.eq_of_vecMul_eq_smul hMetz hu huW hy0 hy1 hy).2]
  · rw [hphi]
    exact hxsW
  · rw [hphi]
    exact hspec.1
  · rw [hphi]
    exact hspec.2
  · intro x hx hx0 hx1
    refine hirr.tendsto_of_hasDerivAt_vecMul_sub hMetz hu huW (fun t ht => ?_) hx0 hx1
    rw [← eigenField_eq_vecMul_sub hM1]
    exact hx t ht

/-- **Eigen's quasispecies model without mutation.** For `q = 0`, every alphabet size `κ`, every
genome length `ℓ` and all fitnesses `f` on `{0, …, ℓ}`, the class mutation matrix is the identity
and every vertex `eⱼ` of the simplex is a zero of Eigen's vector field. So for `ℓ ≥ 1` the zero in
the simplex is not unique, and no point attracts every solution started in the simplex.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, Bull. Math. Biol. 80
(2018) 1689–1712, Section 2 (the model with mutation probability `q`); derived here for
`q = 0`. -/
theorem eigen_q_zero (κ ℓ : ℕ) (f : Fin (ℓ + 1) → ℝ) :
    mutationMatrix κ ℓ 0 = 1 ∧
    (∀ j, eigenField f (mutationMatrix κ ℓ 0) (Pi.single j 1) = 0) ∧
    (1 ≤ ℓ → ¬ ∃! x : Fin (ℓ + 1) → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
      eigenField f (mutationMatrix κ ℓ 0) x = 0) ∧
    (1 ≤ ℓ → ¬ ∃ xs : Fin (ℓ + 1) → ℝ, ∀ x : ℝ → Fin (ℓ + 1) → ℝ,
      (∀ t, 0 ≤ t → HasDerivAt x (eigenField f (mutationMatrix κ ℓ 0) (x t)) t) →
      (∀ i, 0 ≤ x 0 i) → ∑ i, x 0 i = 1 → Tendsto x atTop (𝓝 xs)) := by
  classical
  have hM := mutationMatrix_zero κ ℓ
  have hvert : ∀ j, eigenField f (mutationMatrix κ ℓ 0) (Pi.single j 1) = 0 := by
    intro j
    funext k
    rw [hM]
    by_cases h : k = j
    · subst h
      simp [eigenField, Matrix.one_apply, Pi.single_apply]
    · simp [eigenField, Matrix.one_apply, Pi.single_apply, h]
  have hsimp : ∀ j : Fin (ℓ + 1), (∀ i, 0 ≤ (Pi.single j (1 : ℝ) : Fin (ℓ + 1) → ℝ) i) ∧
      ∑ i, (Pi.single j (1 : ℝ) : Fin (ℓ + 1) → ℝ) i = 1 := fun j =>
    ⟨fun i => by by_cases h : i = j <;> simp [h], by simp⟩
  have hne : ∀ hℓ : 1 ≤ ℓ, (Pi.single (0 : Fin (ℓ + 1)) (1 : ℝ) : Fin (ℓ + 1) → ℝ) ≠
      Pi.single ⟨1, by omega⟩ 1 := by
    intro hℓ h
    have := congrFun h 0
    simp [Fin.ext_iff] at this
  refine ⟨hM, hvert, fun hℓ ⟨x, _, hx⟩ => hne hℓ ?_, fun hℓ ⟨xs, hxs⟩ => hne hℓ ?_⟩
  · exact (hx _ ⟨(hsimp 0).1, (hsimp 0).2, hvert 0⟩).trans
      (hx _ ⟨(hsimp _).1, (hsimp _).2, hvert _⟩).symm
  · have hconst : ∀ j, (Pi.single j (1 : ℝ) : Fin (ℓ + 1) → ℝ) = xs := fun j =>
      tendsto_nhds_unique tendsto_const_nhds (hxs (fun _ => Pi.single j 1)
        (fun t _ => by rw [hvert j]; exact hasDerivAt_const t _) (hsimp j).1 (hsimp j).2)
    exact (hconst 0).trans (hconst _).symm

/-- **Deterministic Moran version of Eigen's finite quasispecies model.** Let `κ ≥ 2`,
`0 < q < 1`, let `f` be positive fitnesses on the classes `{0, …, ℓ}` with class mutation matrix
`M`, and let `x*` have nonnegative entries summing to one with Eigen's vector field zero at `x*`.
Then a vector `y` with nonnegative entries summing to one is a fixed point of the map
`y ↦ (∑ᵢ yᵢ f(i) M(i, k) / ∑ᵢ yᵢ f(i))ₖ` iff Eigen's vector field is zero at `y`; and every
sequence with `xₖ(n + 1) = ∑ᵢ xᵢ(n) f(i) M(i, k) / ∑ᵢ xᵢ(n) f(i)` for all `n` and `k`, whose
initial value has nonnegative entries summing to one, converges to `x*`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, Bull. Math. Biol. 80
(2018) 1689–1712, Section 2: the model (DM) and the remark after Proposition 2.1 that its fixed
point is the same `x*` and attracts its orbits. -/
theorem moran_finite_model (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1) {f : Fin (ℓ + 1) → ℝ}
    (hf : ∀ i, 0 < f i) {xs : Fin (ℓ + 1) → ℝ} (hxs0 : ∀ i, 0 ≤ xs i) (hxs1 : ∑ i, xs i = 1)
    (hxs : eigenField f (mutationMatrix κ ℓ q) xs = 0) :
    (∀ y : Fin (ℓ + 1) → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
      ((fun k => (∑ i, y i * f i * mutationMatrix κ ℓ q i k) / ∑ i, y i * f i) = y ↔
        eigenField f (mutationMatrix κ ℓ q) y = 0)) ∧
    ∀ x : ℕ → Fin (ℓ + 1) → ℝ,
      (∀ n k, x (n + 1) k =
        (∑ i, x n i * f i * mutationMatrix κ ℓ q i k) / ∑ i, x n i * f i) →
      (∀ i, 0 ≤ x 0 i) → ∑ i, x 0 i = 1 → Tendsto x atTop (𝓝 xs) := by
  classical
  set W := Matrix.diagonal f * mutationMatrix κ ℓ q with hW_def
  obtain ⟨hWpos, r, u, hu, huW⟩ := exists_perron_fitnessMatrix hκ hq0 hq1 hf
  have hirr := MetaMathlibExt.Matrix.isSupportIrreducible_of_pos hWpos
  have hMetz : ∀ i j, i ≠ j → 0 ≤ W i j := fun i j _ => (hWpos i j).le
  have hM1 := sum_mutationMatrix κ ℓ q
  have hrow : ∀ (y : Fin (ℓ + 1) → ℝ) k, (y ᵥ* W) k = ∑ i, y i * f i * mutationMatrix κ ℓ q i k :=
    fun y k => by simp [hW_def, Matrix.vecMul, dotProduct, Matrix.diagonal_mul, mul_assoc]
  have hphi_pos : ∀ y : Fin (ℓ + 1) → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
      0 < ∑ i, y i * f i := by
    intro y hy0 hy1
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hy1
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hy0 j) (hf j).le)
      ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hy0 i) (Ne.symm hi)) (hf i)⟩
  refine ⟨fun y hy0 hy1 => ?_, fun x hx hx0 hx1 => ?_⟩
  · have hp := (hphi_pos y hy0 hy1).ne'
    constructor
    · intro h
      funext k
      have hk := congrFun h k
      rw [div_eq_iff hp] at hk
      simp only [eigenField, Pi.zero_apply]
      linarith
    · intro h
      funext k
      have hk := congrFun h k
      simp only [eigenField, Pi.zero_apply] at hk
      rw [div_eq_iff hp]
      linarith
  · have hxW : ∀ n, x (n + 1) = (∑ k, (x n ᵥ* W) k)⁻¹ • (x n ᵥ* W) := by
      intro n
      funext k
      rw [hx n k, hW_def, sum_vecMul_diagonal_mul hM1, ← hW_def, Pi.smul_apply, smul_eq_mul,
        hrow, div_eq_inv_mul]
    have hlim := MetaMathlibExt.Matrix.tendsto_of_eq_inv_sum_smul_vecMul hWpos hu huW hxW hx0 hx1
    have hxsW : xs ᵥ* W = (∑ i, xs i * f i) • xs := by
      rw [eigenField_eq_vecMul_sub hM1, sub_eq_zero, sum_vecMul_diagonal_mul hM1] at hxs
      rw [hW_def]
      exact hxs
    rwa [← (hirr.eq_of_vecMul_eq_smul hMetz hu huW hxs0 hxs1 hxsW).2] at hlim

/-! ### The infinite class system -/

/-- **Vector field of the infinite class system of the quasispecies model.** For fitnesses
`f : ℕ → ℝ`, a real `a` and a sequence `y : ℕ → ℝ`, the `k`-th entry is
`∑_{i=0}^{k} yᵢ f(i) e^{-a} a^{k-i} / (k-i)! - yₖ ∑_{i ≥ 0} yᵢ f(i)`, with the series
`∑_{i ≥ 0} yᵢ f(i)` read as `0` when it does not converge absolutely. -/
noncomputable def infiniteField (f : ℕ → ℝ) (a : ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), y i * f i * (Real.exp (-a) * a ^ (k - i) / (k - i).factorial) -
    y k * ∑' i, y i * f i

/-- **Stationary probability vectors of the infinite quasispecies system.** For fitnesses
`f : ℕ → ℝ` and a real `a`, the sequences `ρ : ℕ → ℝ` with `ρₖ ≥ 0` for every `k`, with
`∑ₖ ρₖ = 1` (a convergent series), and with
`∑_{i=0}^{k} ρᵢ f(i) e^{-a} a^{k-i} / (k-i)! = ρₖ ∑_{i ≥ 0} ρᵢ f(i)` for every `k`, the series
`∑_{i ≥ 0} ρᵢ f(i)` read as `0` when it does not converge absolutely. -/
def IsStationaryProb (f : ℕ → ℝ) (a : ℝ) (ρ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ ρ k) ∧ HasSum ρ 1 ∧ ∀ k, infiniteField f a ρ k = 0

/-- **Index set of the stationary states of the infinite quasispecies system.** For fitnesses
`f : ℕ → ℝ` and a real `a`, the set
`I(f) = {i ∈ ℕ | f(i) e^{-a} > 1 and f(j) < f(i) for every j > i}`. -/
def recordSet (f : ℕ → ℝ) (a : ℝ) : Set ℕ :=
  {i | 1 < f i * Real.exp (-a) ∧ ∀ j, i < j → f j < f i}

variable {f : ℕ → ℝ} {a : ℝ}

-- The exponential series `∑ aᵐ / m! = eᵃ`.
private theorem hasSum_pow_div_factorial (a : ℝ) :
    HasSum (fun m : ℕ => a ^ m / m.factorial) (Real.exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp a

-- The unnormalized stationary weights with leading index `i`: `w i = 1`, `w k = 0` for
-- `k < i`, and `w k = (∑_{j<k} w j f(j) a^{k-j}/(k-j)!) / (f i - f k)` for `k > i`.
private noncomputable def weight (f : ℕ → ℝ) (a : ℝ) (i k : ℕ) : ℝ :=
  if k < i then 0 else if k = i then 1 else
    (∑ j : Fin k, weight f a i j * f j * (a ^ (k - j) / (k - j).factorial)) / (f i - f k)
termination_by k
decreasing_by exact j.isLt

private theorem weight_of_lt {i k : ℕ} (hk : k < i) : weight f a i k = 0 := by
  rw [weight, ite_eq_left hk]

private theorem weight_self (i : ℕ) : weight f a i i = 1 := by
  rw [weight]
  simp

private theorem weight_rec {i k : ℕ} (hik : i < k) (hf : f k < f i) :
    weight f a i k * (f i - f k) =
      ∑ j ∈ Finset.range k, weight f a i j * f j * (a ^ (k - j) / (k - j).factorial) := by
  rw [weight, ite_eq_right (by omega), ite_eq_right (by omega), div_mul_cancel₀ _ (sub_ne_zero.2 hf.ne'),
    Fin.sum_univ_eq_sum_range (fun j => weight f a i j * f j * (a ^ (k - j) / (k - j).factorial))]

-- The weights solve `∑_{j ≤ k} w j f(j) a^{k-j}/(k-j)! = f(i) w k` for every `k`.
private theorem weight_conv {i : ℕ} (hrec : ∀ j, i < j → f j < f i) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), weight f a i j * f j * (a ^ (k - j) / (k - j).factorial) =
      f i * weight f a i k := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one]
  rcases lt_trichotomy k i with hk | hk | hk
  · rw [weight_of_lt hk, Finset.sum_eq_zero fun j hj => by
      rw [weight_of_lt (lt_trans (Finset.mem_range.1 hj) hk)]; ring]
    ring
  · subst hk
    rw [Finset.sum_eq_zero fun j hj => by rw [weight_of_lt (Finset.mem_range.1 hj)]; ring]
    ring
  · rw [← weight_rec hk (hrec k hk)]
    ring

-- The weights are nonnegative when `a ≥ 0`, `f ≥ 0` and `i` is a strict record from the right.
private theorem weight_nonneg (ha : 0 ≤ a) (hf0 : ∀ k, 0 ≤ f k) {i : ℕ}
    (hrec : ∀ j, i < j → f j < f i) (k : ℕ) : 0 ≤ weight f a i k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_trichotomy k i with hk | hk | hk
    · rw [weight_of_lt hk]
    · subst hk
      rw [weight_self]
      exact zero_le_one
    · have h := weight_rec (f := f) (a := a) hk (hrec k hk)
      have hsum : 0 ≤ ∑ j ∈ Finset.range k, weight f a i j * f j * (a ^ (k - j) /
          (k - j).factorial) := Finset.sum_nonneg fun j hj =>
        mul_nonneg (mul_nonneg (ih j (Finset.mem_range.1 hj)) (hf0 j)) (by positivity)
      have hpos : 0 < f i - f k := sub_pos.2 (hrec k hk)
      rw [← h] at hsum
      exact nonneg_of_mul_nonneg_left hsum hpos

-- Partial sums of a convolution with the exponential weights.
private theorem sum_conv_le (ha : 0 ≤ a) {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), g j * (a ^ (k - j) / (k - j).factorial) ≤
      Real.exp a * ∑ j ∈ Finset.range n, g j := by
  rw [Finset.sum_range_diag_flip n (fun j m => g j * (a ^ m / m.factorial)), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg ha _) (hg j)

-- The weights are summable when `i ∈ I(f)`, `a ≥ 0`, `f > 0` and `f → 1`.
private theorem summable_weight (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {i : ℕ} (hi : i ∈ recordSet f a) :
    Summable (weight f a i) := by
  obtain ⟨hi1, hrec⟩ := hi
  have hw0 := weight_nonneg ha (fun k => (hf0 k).le) hrec
  -- `f i > e^a`
  have hfi : Real.exp a < f i := by
    have h := mul_lt_mul_of_pos_right hi1 (Real.exp_pos a)
    rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  set δ : ℝ := (f i - Real.exp a) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- eventually `f i - e^a f k ≥ δ`
  have hev : ∀ᶠ k in atTop, δ ≤ f i - Real.exp a * f k := by
    have h1 : Tendsto (fun k => f i - Real.exp a * f k) atTop (𝓝 (f i - Real.exp a * 1)) :=
      (hlim.const_mul _).const_sub _
    rw [mul_one] at h1
    exact h1.eventually (le_mem_nhds (by rw [hδ]; linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  -- the key inequality `∑_{k < n} w k (f i - e^a f k) ≤ 0`
  have hkey : ∀ n, ∑ k ∈ Finset.range n, weight f a i k * (f i - Real.exp a * f k) ≤ 0 := by
    intro n
    have h1 : ∑ k ∈ Finset.range n, f i * weight f a i k ≤
        Real.exp a * ∑ k ∈ Finset.range n, weight f a i k * f k := by
      have := sum_conv_le ha (g := fun j => weight f a i j * f j)
        (fun j => mul_nonneg (hw0 j) (hf0 j).le) n
      simp only [mul_assoc] at this
      calc ∑ k ∈ Finset.range n, f i * weight f a i k
          = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1),
              weight f a i j * (f j * (a ^ (k - j) / (k - j).factorial)) :=
            Finset.sum_congr rfl fun k _ => by
              rw [← weight_conv hrec k]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := this
    have h2 : ∑ k ∈ Finset.range n, weight f a i k * (f i - Real.exp a * f k) =
        ∑ k ∈ Finset.range n, f i * weight f a i k -
          Real.exp a * ∑ k ∈ Finset.range n, weight f a i k * f k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  -- bounded partial sums
  set C : ℝ := ∑ k ∈ Finset.range K, weight f a i k * (Real.exp a * f k - f i) with hC
  refine summable_of_sum_range_le hw0 (c := ∑ k ∈ Finset.range K, weight f a i k + C / δ)
    fun n => ?_
  rcases le_total n K with hnK | hKn
  · have hC0 : 0 ≤ C / δ := by
      refine div_nonneg ?_ hδ0.le
      have := hkey K
      rw [hC]
      have h3 : ∑ k ∈ Finset.range K, weight f a i k * (Real.exp a * f k - f i) =
          -∑ k ∈ Finset.range K, weight f a i k * (f i - Real.exp a * f k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnK)
      (fun k _ _ => hw0 k) (f := weight f a i)
    linarith
  · have hsplit := Finset.sum_range_add_sum_Ico (weight f a i) hKn
    have htail : δ * ∑ k ∈ Finset.Ico K n, weight f a i k ≤ C := by
      have h4 := hkey n
      rw [← Finset.sum_range_add_sum_Ico _ hKn] at h4
      have h5 : δ * ∑ k ∈ Finset.Ico K n, weight f a i k ≤
          ∑ k ∈ Finset.Ico K n, weight f a i k * (f i - Real.exp a * f k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hK k (Finset.mem_Ico.1 hk).1) (hw0 k)
      have h6 : ∑ k ∈ Finset.range K, weight f a i k * (f i - Real.exp a * f k) = -C := by
        rw [hC, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    have : ∑ k ∈ Finset.Ico K n, weight f a i k ≤ C / δ := by
      rw [le_div_iff₀ hδ0, mul_comm]
      exact htail
    linarith

end Domains.Biology.Dynamics.QuasispeciesLongGenome
