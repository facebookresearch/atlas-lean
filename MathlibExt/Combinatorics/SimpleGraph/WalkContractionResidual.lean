/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix

/-!
# The matrix residual of a regular walk

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Lemma 4.19, pp. 95–96; The source decomposes a regular digraph’s walk matrix; here the
result covers every real doubly stochastic matrix and all contraction parameters t≥0. -/

public section

namespace MathlibExt.Combinatorics.SpectralExpander

open Matrix Finset

/-- **Uniform averaging matrix of a finite walk.**
For a finite vertex set $V$ of size $N$, this real matrix has entry $1/N$ in every position.
On nonempty $V$ it is the walk that chooses the next vertex uniformly, independently of the
current one; acting on a function it gives the constant function equal to its mean.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Lemma 4.19, p. 95; the source defines J as the N × N matrix with every entry 1/N, the walk
matrix of the complete graph with self-loops; here it acts on column vectors as averaging. -/
@[expose] noncomputable def uniformWalk (V : Type*) [Fintype V] : Matrix V V ℝ :=
  fun _ _ ↦ (Fintype.card V : ℝ)⁻¹

variable {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]

omit [Nonempty V] [DecidableEq V] in
private lemma uniform_action (x : V → ℝ) :
    uniformWalk V *ᵥ x = fun _ ↦ (Fintype.card V : ℝ)⁻¹ * ∑ i, x i := by
  funext i; simp only [uniformWalk, mulVec, dotProduct, ← mul_sum]

omit [Nonempty V] [DecidableEq V] in
private lemma orthogonal_const (u : V → ℝ) (hu : ∑ i, u i = 0) (c : ℝ) :
    (fun i ↦ c + u i) ⬝ᵥ (fun i ↦ c + u i) = Fintype.card V * c ^ 2 + u ⬝ᵥ u := by
  simp only [dotProduct, ← sq, add_sq, sum_add_distrib, ← mul_sum, hu, mul_zero, add_zero,
    sum_const, card_univ, nsmul_eq_mul]

private lemma scaled_residual {M : Matrix V V ℝ} {t : ℝ} (hM : M ∈ doublyStochastic ℝ V)
    (hb : IsSpectralBound M t) (x : V → ℝ) :
    let y := (M - (1 - t) • uniformWalk V) *ᵥ x
    y ⬝ᵥ y ≤ t ^ 2 * (x ⬝ᵥ x) := by
  intro y
  let c := (Fintype.card V : ℝ)⁻¹ * ∑ i, x i
  let u (i : V) := x i - c
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hu : ∑ i, u i = 0 := by simp [u, c, sum_sub_distrib, hn]
  have hx : x = (fun _ ↦ c) + u := by funext i; simp [u]
  have hMx : M *ᵥ x = (fun _ ↦ c) + M *ᵥ u := by
    rw [hx, mulVec_add]
    congr 1; funext i
    simp [mulVec, dotProduct, ← sum_mul, sum_row_of_mem_doublyStochastic hM]
  have hy : y = fun i ↦ t * c + (M *ᵥ u) i := by
    funext i
    simp only [y, sub_mulVec, smul_mulVec, uniform_action, hMx, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; change c + _ - (1 - t) * c = _; ring
  have hz := (sum_mulVec_of_mem_doublyStochastic (x := u) hM).trans hu
  have he : x ⬝ᵥ x = Fintype.card V * c ^ 2 + u ⬝ᵥ u := by
    convert orthogonal_const u hu c using 1; rw [hx]; rfl
  rw [hy, orthogonal_const _ hz, he]
  nlinarith only [hb u hu]

/-- **Matrix decomposition of a centered spectral contraction.**
Let $M$ be a real doubly stochastic matrix on a nonempty finite vertex set with decidable
equality and $t\ge0$. The centered spectral bound $\|Mx\|_2\le t\|x\|_2$ for every sum-zero
vector is equivalent to a single matrix identity $M=(1-t)J+tE$, where $J$ is uniform
averaging and $\|Ex\|_2\le\|x\|_2$ for every real vector, not just centered vectors.
Norms are expressed by squared dot products. At $t=0$ the identity forces $M=J$ and one may
take $E=0$; at $t=1$ the residual is $M$ itself. No sign condition on the entries of $E$ is
part of the equivalence.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, Lemma 4.19, pp. 95–96; The book treats a regular digraph with spectral expansion 1−λ; here
the iff holds for real doubly stochastic matrices, all t≥0, including t=0 without division. -/
theorem spectralBound_iff_residual {M : Matrix V V ℝ} (hM : M ∈ doublyStochastic ℝ V)
    {t : ℝ} (ht : 0 ≤ t) : IsSpectralBound M t ↔ ∃ E : Matrix V V ℝ,
      M = (1 - t) • uniformWalk V + t • E ∧ ∀ x : V → ℝ, (E *ᵥ x) ⬝ᵥ (E *ᵥ x) ≤ x ⬝ᵥ x := by
  constructor
  · intro hb
    rcases ht.eq_or_lt with h | h
    · subst t
      have he : M - (1 - (0 : ℝ)) • uniformWalk V = 0 := by
        apply mulVec_injective; funext x
        have hx := scaled_residual hM hb x
        simp only [zero_pow (by decide : 2 ≠ 0), zero_mul] at hx
        rw [zero_mulVec]; apply dotProduct_self_eq_zero.mp
        exact le_antisymm hx (sum_nonneg fun i _ ↦ mul_self_nonneg _)
      refine ⟨0, ?_, fun x ↦ ?_⟩
      · simpa using sub_eq_zero.mp he
      · simpa [dotProduct] using (sum_nonneg (s := univ) (fun i _ ↦ mul_self_nonneg (x i)))
    · let A := M - (1 - t) • uniformWalk V
      refine ⟨t⁻¹ • A, ?_, fun x ↦ ?_⟩
      · rw [smul_smul, mul_inv_cancel₀ h.ne', one_smul]; dsimp only [A]; abel
      · rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have he := mul_le_mul_of_nonneg_left (scaled_residual hM hb x) (sq_nonneg t⁻¹)
        change t⁻¹ ^ 2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) ≤ t⁻¹ ^ 2 * (t ^ 2 * _) at he
        calc _ = t⁻¹ ^ 2 * ((A *ᵥ x) ⬝ᵥ (A *ᵥ x)) := by ring
             _ ≤ _ := he.trans_eq (by field_simp)
  · rintro ⟨E, he, hn⟩ x hx
    have h : M *ᵥ x = t • (E *ᵥ x) := by
      rw [he, add_mulVec, smul_mulVec, uniform_action, hx, mul_zero, smul_mulVec]
      rw [show (fun _ : V ↦ (0 : ℝ)) = 0 from rfl, smul_zero, zero_add]
    rw [h, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (hn x) (sq_nonneg t)

/-- **Uniqueness and stochasticity of the positive-parameter residual.**
For a real doubly stochastic $M$ on $N>0$ vertices with decidable equality, suppose $t>0$ and
$M=(1-t)J+tE$, where $J$ averages uniformly. Then $E$ is uniquely determined by the formula
$E=t^{-1}(M-(1-t)J)$. Its row and column sums are one, and it is doubly stochastic exactly
when every entry of $M$ is at least $(1-t)/N$. These conclusions need the matrix identity but
not a spectral hypothesis.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.2, proof and remark following Lemma 4.19, pp. 95–96; the source's proof gives the quotient
formula and uE = u (every column of E sums to one), and notes that E may have negative entries;
derived here: uniqueness for t>0, unit row sums, and that E is doubly stochastic iff every
Mᵢⱼ ≥ (1−t)/N. -/
theorem residual_stochastic_iff {M E : Matrix V V ℝ} (hM : M ∈ doublyStochastic ℝ V)
    {t : ℝ} (ht : 0 < t) (he : M = (1 - t) • uniformWalk V + t • E) :
    E = t⁻¹ • (M - (1 - t) • uniformWalk V) ∧
      (∀ i, ∑ j, E i j = 1) ∧ (∀ j, ∑ i, E i j = 1) ∧
      (E ∈ doublyStochastic ℝ V ↔ ∀ i j, (1 - t) / Fintype.card V ≤ M i j) := by
  have hEntry (i j) : M i j = (1 - t) * (Fintype.card V : ℝ)⁻¹ + t * E i j := by
    simpa [uniformWalk] using congrFun (congrFun he i) j
  have hN : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hr (i : V) := sum_row_of_mem_doublyStochastic hM i
  have hc (j : V) := sum_col_of_mem_doublyStochastic hM j
  have hconst : (Fintype.card V : ℝ) * ((1 - t) * (Fintype.card V : ℝ)⁻¹) = 1 - t := by field_simp
  simp_rw [hEntry, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hconst, ← mul_sum] at hr hc
  have cancel (a : ℝ) (h : 1 - t + t * a = 1) : a = 1 := by
    apply mul_left_cancel₀ ht.ne'; linarith only [h]
  have hr' i : ∑ j, E i j = 1 := cancel _ (hr i)
  have hc' j : ∑ i, E i j = 1 := cancel _ (hc j)
  refine ⟨?_, hr', hc', ?_⟩
  · ext i j; simp [uniformWalk, hEntry]; field_simp
  · rw [mem_doublyStochastic_iff_sum]
    simp only [hr', hc', forall_const, and_self, and_true, div_eq_mul_inv]
    constructor
    · intro h i j; rw [hEntry]; linarith [mul_nonneg ht.le (h i j)]
    · intro h i j; apply (mul_nonneg_iff_of_pos_left ht).mp
      linarith only [h i j, hEntry i j]

end MathlibExt.Combinatorics.SpectralExpander
