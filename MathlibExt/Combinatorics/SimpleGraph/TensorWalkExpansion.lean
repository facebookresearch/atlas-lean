/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Synchronous products of finite regular walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Definitions 4.31–4.32 and Lemma 4.33, pp. 106–109: the book tensors regular labeled
graphs and obtains the smaller spectral gap. Here label multiplicities are counted explicitly
and the centered contraction argument is proved for doubly stochastic matrices. -/

public section

namespace MathlibExt.Combinatorics.SpectralExpander

open Matrix Finset Real
open scoped Kronecker

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- **Vertex count, degree and transition probabilities of the labeled product.**
On finite vertex sets $V,W$ with decidable equality, let $f,g$ be neighbor maps with finite
label sets $D,E$. When both sets are nonempty, sample their labels independently and uniformly. The
paired neighbor map has $|V||W|$ vertices and $|D||E|$ labels per vertex. For any ordered pair
of product vertices, the fraction of labels realizing that transition is the product of the
two component fractions (division by zero gives zero). Repeated neighbors retain multiplicity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Definitions 4.31–4.32, pp. 106–107: a pair of labels moves both coordinates
independently; sizes and degrees multiply. Here the transition fractions are computed with
multiplicities; their probability interpretation requires nonempty label sets (division by zero
is totalized). -/
theorem tensor_neighbor_counts {D E : Type*} [Fintype D] [Fintype E]
    (f : V → D → V) (g : W → E → W) :
    let next (x : V × W) (a : D × E) := (f x.1 a.1, g x.2 a.2)
    Fintype.card (V × W) = Fintype.card V * Fintype.card W ∧
      Fintype.card (D × E) = Fintype.card D * Fintype.card E ∧
      ∀ x y, (#{a | next x a = y} : ℝ) / Fintype.card (D × E) =
        ((#{a | f x.1 a = y.1} : ℝ) / Fintype.card D) *
          ((#{b | g x.2 b = y.2} : ℝ) / Fintype.card E) := by
  intro next
  refine ⟨Fintype.card_prod .., Fintype.card_prod .., fun x y ↦ ?_⟩
  have h : univ.filter (fun a ↦ next x a = y) =
      (univ.filter fun a ↦ f x.1 a = y.1) ×ˢ (univ.filter fun b ↦ g x.2 b = y.2) := by
    ext a; simp [next, Prod.ext_iff]
  rw [h, card_product, Fintype.card_prod]; push_cast; ring

private abbrev en {I : Type*} [Fintype I] (x : I → ℝ) := ∑ i, x i ^ 2

omit [DecidableEq V] in
private lemma bounded {P : Matrix V V ℝ} {a : ℝ} (h : IsSpectralBound P a) (x : V → ℝ)
    (hx : ∑ i, x i = 0) : en (P *ᵥ x) ≤ a ^ 2 * en x := by
  simpa only [en, dotProduct, sq] using h x hx

private lemma full {P : Matrix V V ℝ} (hP : P ∈ doublyStochastic ℝ V) (x : V → ℝ) :
    en (P *ᵥ x) ≤ en x := by
  have hj (i : V) : (P *ᵥ x) i ^ 2 ≤ ∑ j, P i j * x j ^ 2 := by
    let y := (P *ᵥ x) i
    have h := sum_nonneg (s := univ) (fun j _ ↦ mul_nonneg (hP.1 i j) (sq_nonneg (x j - y)))
    have ht (j : V) : P i j * (x j - y) ^ 2 =
        P i j * x j ^ 2 - (P i j * x j) * (2 * y) + P i j * y ^ 2 := by ring
    simp only [ht, sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_row_of_mem_doublyStochastic hP,
      one_mul, show (∑ j, P i j * x j) = y from rfl] at h
    change y ^ 2 ≤ _
    linarith
  calc _ ≤ ∑ i, ∑ j, P i j * x j ^ 2 := sum_le_sum fun i _ ↦ hj i
       _ = _ := by rw [sum_comm]; simp_rw [← sum_mul, sum_col_of_mem_doublyStochastic hP, one_mul]

private lemma split_en {I : Type*} [Fintype I] (b : ℝ) (r : I → ℝ) (hr : ∑ j, r j = 0) :
    en (fun j ↦ b + r j) = Fintype.card I * b ^ 2 + en r := by
  simp [en, add_sq, sum_add_distrib, ← mul_sum, hr]

omit [DecidableEq V] [DecidableEq W] in
private lemma step (P : Matrix V V ℝ) (Q : Matrix W W ℝ) (x : V × W → ℝ) (i : V) (j : W) :
    ((P ⊗ₖ Q) *ᵥ x) (i, j) = ∑ a, P i a * (Q *ᵥ (fun b ↦ x (a, b))) j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, mul_assoc, mul_sum]

private lemma stochastic {P : Matrix V V ℝ} {Q : Matrix W W ℝ} (hp : P ∈ doublyStochastic ℝ V)
    (hq : Q ∈ doublyStochastic ℝ W) : P ⊗ₖ Q ∈ doublyStochastic ℝ (V × W) := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j ↦ mul_nonneg (hp.1 _ _) (hq.1 _ _), ?_, ?_⟩
  · rintro ⟨i, j⟩; simp only [Fintype.sum_prod_type, kronecker_apply, ← mul_sum,
      sum_row_of_mem_doublyStochastic hq, mul_one, sum_row_of_mem_doublyStochastic hp]
  · rintro ⟨i, j⟩; simp only [Fintype.sum_prod_type, kronecker_apply, ← mul_sum,
      sum_col_of_mem_doublyStochastic hq, mul_one, sum_col_of_mem_doublyStochastic hp]

/-- **Centered spectral contraction of synchronous walks.**
Let $P,Q$ be doubly stochastic real transition matrices on finite nonempty sets with decidable
equality. Suppose that on functions of sum zero their Euclidean norms contract by factors at
most $a,b\ge0$, respectively. The independent synchronous walk has transition matrix
$P\otimes Q$, which is doubly stochastic and contracts the centered subspace by at most
$\max(a,b)$. The squared-norm convention means $\|Px\|_2^2\le a^2\|x\|_2^2$ on this subspace.
Conversely any nonnegative centered contraction bound for the product is a bound for each
factor, since functions of just one coordinate lift without changing the norm ratio.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.3.2.2, Lemma 4.33, pp. 107–109: regular graph factors with gaps γ₁,γ₂ give gap at least
min(γ₁,γ₂). Here finite doubly stochastic matrices satisfy the max contraction upper bound, and
lifting one-coordinate functions shows every product bound holds for both factors; arbitrary
upper estimates need not be optimal. -/
theorem tensor_walk_expansion [Nonempty V] [Nonempty W] (P : Matrix V V ℝ) (Q : Matrix W W ℝ)
    (hp : P ∈ doublyStochastic ℝ V) (hq : Q ∈ doublyStochastic ℝ W) :
    P ⊗ₖ Q ∈ doublyStochastic ℝ (V × W) ∧
      (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IsSpectralBound P a → IsSpectralBound Q b →
        IsSpectralBound (P ⊗ₖ Q) (max a b)) ∧
      ∀ c : ℝ, IsSpectralBound (P ⊗ₖ Q) c → IsSpectralBound P c ∧ IsSpectralBound Q c := by
  refine ⟨stochastic hp hq, ?_, ?_⟩
  · intro a b ha hb hPa hQb x hx
    let M : ℝ := Fintype.card W
    have hM : M ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let μ (i : V) := (∑ j, x (i, j)) / M
    let r (i : V) (j : W) := x (i, j) - μ i
    have hμ : ∑ i, μ i = 0 := by
      rw [show (∑ i, μ i) = _ from (sum_div ..).symm, ← Fintype.sum_prod_type x, hx, zero_div]
    have hr (i) : ∑ j, r i j = 0 := by
      simp [r, μ, sum_sub_distrib, M]; field_simp; ring
    let v (i : V) := Q *ᵥ r i
    let w (i : V) (j : W) := ∑ l, P i l * v l j
    have hv (i) : ∑ j, v i j = 0 := (sum_mulVec_of_mem_doublyStochastic hq).trans (hr i)
    have hw (i) : ∑ j, w i j = 0 := by
      simp only [w, sum_comm (s := univ (α := W)), ← mul_sum, hv, mul_zero, sum_const_zero]
    have hstep (i j) : ((P ⊗ₖ Q) *ᵥ x) (i, j) = (P *ᵥ μ) i + w i j := by
      rw [step]
      have hh (l : V) : (Q *ᵥ (fun z ↦ x (l, z))) j = μ l + v l j := by
        have he : (fun z ↦ x (l, z)) = (fun _ ↦ μ l) + r l := funext fun z ↦ by simp [r]
        rw [he, mulVec_add]; simp only [Pi.add_apply, v, mulVec, dotProduct, ← sum_mul,
          sum_row_of_mem_doublyStochastic hq, one_mul]
      simp_rw [hh, mul_add, sum_add_distrib]; rfl
    have hwen : (∑ i, en (w i)) ≤ ∑ i, en (v i) := by
      dsimp only [en]; rw [sum_comm, sum_comm (s := univ (α := V)) (f := fun i j ↦ v i j ^ 2)]
      exact sum_le_sum fun j _ ↦ full hp (fun l ↦ v l j)
    have hven : (∑ i, en (v i)) ≤ b ^ 2 * ∑ i, en (r i) := by
      rw [mul_sum]; exact sum_le_sum fun i _ ↦ bounded hQb _ (hr i)
    have hex (i j) : x (i, j) = μ i + r i j := by simp [r]
    have input : (∑ p, x p ^ 2) = M * en μ + ∑ i, en (r i) := by
      rw [Fintype.sum_prod_type (fun p ↦ x p ^ 2)]
      simp_rw [hex, show ∀ i, (∑ j, (μ i + r i j) ^ 2) = _ from fun i ↦ split_en _ _ (hr i)]
      rw [sum_add_distrib, ← mul_sum]
    have output : (∑ p, ((P ⊗ₖ Q) *ᵥ x) p ^ 2) = M * en (P *ᵥ μ) + ∑ i, en (w i) := by
      rw [Fintype.sum_prod_type (fun p ↦ ((P ⊗ₖ Q) *ᵥ x) p ^ 2)]
      simp_rw [hstep, show ∀ i, (∑ j, ((P *ᵥ μ) i + w i j) ^ 2) = _ from
        fun i ↦ split_en _ _ (hw i)]
      rw [sum_add_distrib, ← mul_sum]
    have hsA := (sq_le_sq₀ ha (ha.trans (le_max_left a b))).mpr (le_max_left a b)
    have hsB := (sq_le_sq₀ hb (hb.trans (le_max_right a b))).mpr (le_max_right a b)
    simp only [dotProduct, ← sq, input, output]
    have hm : 0 ≤ M := Nat.cast_nonneg _
    have hmean := mul_le_mul_of_nonneg_left (bounded hPa _ hμ) hm
    have h1 := mul_le_mul_of_nonneg_right hsA (show 0 ≤ M * en μ from
      mul_nonneg hm (sum_nonneg fun i _ ↦ sq_nonneg (μ i)))
    have h2 := mul_le_mul_of_nonneg_right hsB (show 0 ≤ ∑ i, en (r i) from
      sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sq_nonneg (r i j))
    nlinarith only [hmean, h1, h2, hwen.trans hven]
  · intro c h
    constructor
    · intro x hx
      let lift (p : V × W) := x p.1
      have hl : ∑ p, lift p = 0 := by simp [lift, Fintype.sum_prod_type, ← mul_sum, hx]
      have he (i j) : ((P ⊗ₖ Q) *ᵥ lift) (i, j) = (P *ᵥ x) i := by
        rw [step]; simp [lift, mulVec, dotProduct, ← sum_mul, sum_row_of_mem_doublyStochastic hq]
      have ht := h lift hl
      simp only [lift, dotProduct, Fintype.sum_prod_type, he, sum_const, card_univ, nsmul_eq_mul,
        ← mul_sum] at ht
      apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < Fintype.card W by positivity)).mp
      simpa only [dotProduct, mul_left_comm (Fintype.card _ : ℝ) (c ^ 2)] using ht
    · intro x hx
      let lift (p : V × W) := x p.2
      have hl : ∑ p, lift p = 0 := by simp [lift, Fintype.sum_prod_type, hx]
      have he (i j) : ((P ⊗ₖ Q) *ᵥ lift) (i, j) = (Q *ᵥ x) j := by
        simp [step, lift, ← sum_mul, sum_row_of_mem_doublyStochastic hp]
      have ht := h lift hl
      simp only [lift, dotProduct, Fintype.sum_prod_type_right, he, sum_const, card_univ,
        nsmul_eq_mul, ← mul_sum] at ht
      apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < Fintype.card V by positivity)).mp
      simpa only [dotProduct, mul_left_comm (Fintype.card _ : ℝ) (c ^ 2)] using ht

end MathlibExt.Combinatorics.SpectralExpander
