/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.LinearCombination

/-!
# Injective matrix-product numbers for nucleotide sequences

The Nubeam method of Dai and Guan maps a sequencing read to a point of `ℝ ^ 4`. The read, over the
nucleotides `A, C, G, T` with masked positions `N`, is split into four binary strings, one for each
nucleotide; a binary string `b_1 ⋯ b_l` is sent to the product `M_{b_1} ⋯ M_{b_l}` of the matrices
`M_0 = !![1, 0; 1, 1]` and `M_1 = !![1, 1; 0, 1]`, and that product to the number
`log tr (W M_B)`, for a weight matrix `W` whose entries are `1, √2, √3, √5` in some order. This
file proves that the product determines the string, that the weighted trace determines an integer
matrix, and so that two reads of the same length have the same numbers only when they are equal,
masked positions included. The reads are taken over any alphabet `α`, the nucleotides in the
source, and nothing here depends on biology.

The weighted trace determines an integer matrix because `1, √2, √3, √5` are linearly independent
over `ℚ`, which is proved here from the irrationality of the square roots of
`2, 3, 5, 6, 10, 15, 30`.

## Main results

* `Matrix.product_numbers_injective`: for a real `2 × 2` matrix `W` whose four entries are
  `1, √2, √3, √5` in some order, `M_1 = M_0ᵀ`; distinct binary strings have distinct products
  (Proposition 1 of the source); `tr (W F) = tr (W G) ↔ F = G` for integer matrices `F` and `G`
  (Proposition 2); and two reads of the same length, with masked positions, have the same numbers
  if and only if they are equal.

## References

* H. Dai and Y. Guan, "The Nubeam reference-free approach to analyze metagenomic sequencing reads",
  *Genome Research* 30(9) (2020), 1364–1375, Results, "Nubeam" and "Nubeam includes the k-mer
  method as a special case". https://doi.org/10.1101/gr.261750.120
-/

namespace Matrix

/-- A rational combination `q + r x` of `1` and an irrational number `x` vanishes only when
`q = r = 0`. -/
private theorem eq_zero_of_add_mul_eq_zero {x : ℝ} (hx : Irrational x) {q r : ℚ}
    (h : (q : ℝ) + r * x = 0) : q = 0 ∧ r = 0 := by
  obtain rfl : r = 0 := by
    by_contra hr
    refine hx ⟨-q / r, ?_⟩
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr
    push_cast
    field_simp
    linarith
  simpa using h

/-- If `√m`, `√n` and `√(m n)` are irrational, a rational combination `x √m + y √n` is rational
only when `x = y = 0`. -/
private theorem eq_zero_of_mul_sqrt_add_mul_sqrt {m n : ℚ} (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hm : Irrational √(m : ℝ)) (hn : Irrational √(n : ℝ)) (hmn : Irrational √((m : ℝ) * n))
    {x y q : ℚ} (h : (x : ℝ) * √(m : ℝ) + y * √(n : ℝ) = q) : x = 0 ∧ y = 0 := by
  have hm0' : (0 : ℝ) ≤ m := by exact_mod_cast hm0
  have hn0' : (0 : ℝ) ≤ n := by exact_mod_cast hn0
  have hsq : ((x ^ 2 * m + y ^ 2 * n - q ^ 2 : ℚ) : ℝ) + (2 * x * y : ℚ) * √((m : ℝ) * n) = 0 := by
    rw [Real.sqrt_mul hm0']
    push_cast
    linear_combination (x * √(m : ℝ) + y * √(n : ℝ) + q) * h - x ^ 2 * Real.sq_sqrt hm0' -
      y ^ 2 * Real.sq_sqrt hn0'
  have hxy : x * y = 0 := by
    have := (eq_zero_of_add_mul_eq_zero hmn hsq).2
    linarith
  rcases mul_eq_zero.1 hxy with rfl | rfl
  · refine ⟨rfl, (eq_zero_of_add_mul_eq_zero hn (q := -q) ?_).2⟩
    push_cast at h ⊢
    linarith
  · refine ⟨(eq_zero_of_add_mul_eq_zero hm (q := -q) ?_).2, rfl⟩
    push_cast at h ⊢
    linarith

/-- **Linear independence of `1, √2, √3, √5` over `ℚ`.** -/
private theorem eq_zero_of_add_mul_sqrt_two_add {a b c d : ℚ}
    (h : (a : ℝ) + b * √2 + c * √3 + d * √5 = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have h2 : Irrational √((2 : ℚ) : ℝ) := by norm_num
  have h3 : Irrational √((3 : ℚ) : ℝ) := by norm_num
  have h5 : Irrational √((5 : ℚ) : ℝ) := by norm_num
  have s2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have s3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have s5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have s15 : √3 * √5 = √15 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  -- Squaring `a + b √2 = -(c √3 + d √5)` leaves a rational combination of `√2` and `√15`.
  have habcd := eq_zero_of_mul_sqrt_add_mul_sqrt (m := 2) (n := 15) (by norm_num) (by norm_num) h2
    (by norm_num) (by norm_num) (x := 2 * a * b) (y := -2 * c * d)
    (q := 3 * c ^ 2 + 5 * d ^ 2 - a ^ 2 - 2 * b ^ 2) (by
      push_cast
      linear_combination (a + b * √2 - c * √3 - d * √5) * h - b ^ 2 * s2 + c ^ 2 * s3 +
        d ^ 2 * s5 + 2 * c * d * s15)
  have hab : a * b = 0 := by linarith [habcd.1]
  have hcd : c * d = 0 := by linarith [habcd.2]
  rcases mul_eq_zero.1 hab with rfl | rfl <;> rcases mul_eq_zero.1 hcd with rfl | rfl
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_mul_sqrt_add_mul_sqrt (m := 2) (n := 5) (by norm_num)
      (by norm_num) h2 h5 (by norm_num) (x := b) (y := d) (q := 0) (by push_cast at h ⊢; linarith)
    simp
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_mul_sqrt_add_mul_sqrt (m := 2) (n := 3) (by norm_num)
      (by norm_num) h2 h3 (by norm_num) (x := b) (y := c) (q := 0) (by push_cast at h ⊢; linarith)
    simp
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_add_mul_eq_zero h5 (q := a) (r := d)
      (by push_cast at h ⊢; linarith)
    simp
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_add_mul_eq_zero h3 (q := a) (r := c)
      (by push_cast at h ⊢; linarith)
    simp

/-- The matrix `M_0`, which a binary digit `0` stands for. -/
local notation "M₀" => !![(1 : ℤ), 0; 1, 1]

/-- The matrix `M_1`, which a binary digit `1` stands for. -/
local notation "M₁" => !![(1 : ℤ), 1; 0, 1]

/-- The entries of a product of copies of `M₀` and `M₁` are nonnegative, and its diagonal entries
are at least `1`. -/
private theorem le_prod_apply (B : List Bool) :
    (∀ i j, 0 ≤ (B.map fun b : Bool => if b then M₁ else M₀).prod i j) ∧
      ∀ i, 1 ≤ (B.map fun b : Bool => if b then M₁ else M₀).prod i i := by
  induction B with
  | nil => exact ⟨fun i j => by by_cases h : i = j <;> simp [h], by simp⟩
  | cons b B ih =>
    obtain ⟨h0, h1⟩ := ih
    simp only [List.map_cons, List.prod_cons]
    generalize (B.map fun b : Bool => if b then M₁ else M₀).prod = P at h0 h1 ⊢
    have := h0 0 0; have := h0 0 1; have := h0 1 0; have := h0 1 1; have := h1 0; have := h1 1
    refine ⟨fun i j => ?_, fun i => ?_⟩ <;> fin_cases i <;> try fin_cases j
    all_goals cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> omega

/-- A product `M_b P` of `M₀` or `M₁` with a matrix whose entries are nonnegative and whose diagonal
entries are positive is not the identity, and it determines `b` and `P`. -/
private theorem mul_eq_mul_iff {b c : Bool} {P Q : Matrix (Fin 2) (Fin 2) ℤ}
    (hP0 : ∀ i j, 0 ≤ P i j) (hP1 : ∀ i, 1 ≤ P i i) (hQ0 : ∀ i j, 0 ≤ Q i j)
    (hQ1 : ∀ i, 1 ≤ Q i i) :
    (if b then M₁ else M₀) * P ≠ 1 ∧
      ((if b then M₁ else M₀) * P = (if c then M₁ else M₀) * Q ↔ b = c ∧ P = Q) := by
  have := hP0 0 1; have := hP0 1 0; have := hP1 0; have := hP1 1
  have := hQ0 0 1; have := hQ0 1 0; have := hQ1 0; have := hQ1 1
  simp only [Ne, ← Matrix.ext_iff, Fin.forall_fin_two]
  cases b <;> cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> omega

/-- **Proposition 1.** Distinct binary strings have distinct products of `M₀` and `M₁`. -/
private theorem prod_injective :
    Function.Injective fun B : List Bool => (B.map fun b : Bool => if b then M₁ else M₀).prod := by
  intro B C h
  induction B generalizing C with
  | nil =>
    cases C with
    | nil => rfl
    | cons c C =>
      obtain ⟨h0, h1⟩ := le_prod_apply C
      exact absurd h.symm (mul_eq_mul_iff (c := c) h0 h1 h0 h1).1
  | cons b B ih =>
    obtain ⟨hB0, hB1⟩ := le_prod_apply B
    cases C with
    | nil => exact absurd h (mul_eq_mul_iff (c := b) hB0 hB1 hB0 hB1).1
    | cons c C =>
      obtain ⟨hC0, hC1⟩ := le_prod_apply C
      obtain ⟨rfl, h'⟩ := ((mul_eq_mul_iff hB0 hB1 hC0 hC1).2).1 h
      rw [ih h']

/-- **Proposition 2.** For a weight matrix whose entries are `1, √2, √3, √5` in some order, the
weighted trace `tr (W F)` determines the integer matrix `F`. -/
private theorem trace_mul_eq_iff {W : Matrix (Fin 2) (Fin 2) ℝ} {σ : Equiv.Perm (Fin 4)}
    (hW : W = !![![1, √2, √3, √5] (σ 0), ![1, √2, √3, √5] (σ 1);
      ![1, √2, √3, √5] (σ 2), ![1, √2, √3, √5] (σ 3)]) (F G : Matrix (Fin 2) (Fin 2) ℤ) :
    (W * F.map (Int.cast : ℤ → ℝ)).trace = (W * G.map (Int.cast : ℤ → ℝ)).trace ↔ F = G := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  set d : Fin 4 → ℤ := ![F 0 0 - G 0 0, F 1 0 - G 1 0, F 0 1 - G 0 1, F 1 1 - G 1 1] with hd
  have hsum : ∑ k, (d k : ℝ) * ![1, √2, √3, √5] (σ k) = 0 := by
    subst hW
    simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at h
    simp [Fin.sum_univ_four, d]
    linarith
  rw [← Equiv.sum_comp σ.symm] at hsum
  simp only [Equiv.apply_symm_apply, Fin.sum_univ_four] at hsum
  have h0 := eq_zero_of_add_mul_sqrt_two_add (a := d (σ.symm 0)) (b := d (σ.symm 1))
    (c := d (σ.symm 2)) (d := d (σ.symm 3)) (by push_cast; simpa using hsum)
  simp only [Int.cast_eq_zero] at h0
  obtain ⟨h0₀, h0₁, h0₂, h0₃⟩ := h0
  have hd0 : ∀ k, d k = 0 := by
    intro k
    obtain ⟨m, rfl⟩ := σ.symm.surjective k
    fin_cases m <;> assumption
  have e00 := hd0 0; have e10 := hd0 1; have e01 := hd0 2; have e11 := hd0 3
  simp only [hd, Fin.isValue, Matrix.cons_val_zero, sub_eq_zero, Matrix.cons_val_one,
    Matrix.cons_val] at e00 e10 e01 e11
  ext i j
  fin_cases i <;> fin_cases j
  exacts [e00, e01, e10, e11]

/-- The weighted trace of a product of copies of `M₀` and `M₁` is positive. -/
private theorem trace_mul_prod_pos {W : Matrix (Fin 2) (Fin 2) ℝ} {σ : Equiv.Perm (Fin 4)}
    (hW : W = !![![1, √2, √3, √5] (σ 0), ![1, √2, √3, √5] (σ 1);
      ![1, √2, √3, √5] (σ 2), ![1, √2, √3, √5] (σ 3)]) (B : List Bool) :
    0 < (W * (B.map fun b : Bool => if b then M₁ else M₀).prod.map (Int.cast : ℤ → ℝ)).trace := by
  have hw : ∀ k, 0 < ![(1 : ℝ), √2, √3, √5] k := by
    intro k
    fin_cases k <;> simp
  obtain ⟨h0, h1⟩ := le_prod_apply B
  generalize (B.map fun b : Bool => if b then M₁ else M₀).prod = P at h0 h1
  have h00 := h1 0; have h10 := h0 1 0; have h01 := h0 0 1; have h11 := h1 1
  subst hW
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  have h00' : (1 : ℝ) ≤ P 0 0 := by exact_mod_cast h00
  have h10' : (0 : ℝ) ≤ P 1 0 := by exact_mod_cast h10
  have h01' : (0 : ℝ) ≤ P 0 1 := by exact_mod_cast h01
  have h11' : (1 : ℝ) ≤ P 1 1 := by exact_mod_cast h11
  have := hw (σ 0); have := hw (σ 1); have := hw (σ 2); have := hw (σ 3)
  positivity

/-- **Injective matrix-product numbers for nucleotide sequences.** Let `M_0 = !![1, 0; 1, 1]` and
`M_1 = !![1, 1; 0, 1]` be integer matrices, and send a binary string `B = b_1 ⋯ b_l` (a list of
booleans, `true` for the digit `1`) to the product `M_B = M_{b_1} M_{b_2} ⋯ M_{b_l}`, the identity
for the empty string. Let `W` be a real `2 × 2` matrix whose four entries are `1, √2, √3, √5` in
some order: `W = !![w (σ 0), w (σ 1); w (σ 2), w (σ 3)]` for a permutation `σ` of `Fin 4`, where
`w = ![1, √2, √3, √5]`. A read of length `l` over an alphabet `α` (the nucleotides `A, C, G, T` in
the source), possibly with masked positions `N`, is a map `u : Fin l → Option α`, with `none` at
the masked positions. For each letter `x` it gives the binary string `B^{(x)}` whose `j`-th digit
is `1` exactly when `u j = some x`, so a masked position gives `0` in every string, and the read is
represented by the family of numbers `log tr (W M_{B^{(x)}})`, `x ∈ α`, the quadruplet of the
source when `α` is the four nucleotides. Then:

1. `M_1 = M_0ᵀ`.
2. (Proposition 1.) Distinct binary strings, of any lengths, give distinct product matrices:
   `B ↦ M_B` is injective.
3. (Proposition 2.) For integer matrices `F` and `G`, `tr (W F) = tr (W G)` if and only if
   `F = G`.
4. (Corollary.) Two reads `u` and `v` of the same length `l` have the same family of numbers if and
   only if `u = v`, masked positions included.

Source: H. Dai and Y. Guan, "The Nubeam reference-free approach to analyze metagenomic sequencing
reads", *Genome Research* 30(9) (2020), 1364–1375, Results, "Nubeam" (the encoding) and "Nubeam
includes the k-mer method as a special case" (Propositions 1 and 2 and the correspondence of reads
and quadruplets). -/
public theorem product_numbers_injective {α : Type*} [DecidableEq α]
    (W : Matrix (Fin 2) (Fin 2) ℝ)
    (hW : ∃ σ : Equiv.Perm (Fin 4), W = !![![1, √2, √3, √5] (σ 0), ![1, √2, √3, √5] (σ 1);
      ![1, √2, √3, √5] (σ 2), ![1, √2, √3, √5] (σ 3)]) :
    M₁ = Matrix.transpose M₀ ∧
    Function.Injective (fun B : List Bool => (B.map fun b : Bool => if b then M₁ else M₀).prod) ∧
    (∀ F G : Matrix (Fin 2) (Fin 2) ℤ,
      (W * F.map (Int.cast : ℤ → ℝ)).trace = (W * G.map (Int.cast : ℤ → ℝ)).trace ↔ F = G) ∧
    ∀ (l : ℕ) (u v : Fin l → Option α),
      (fun x => Real.log (W * ((List.ofFn fun j => decide (u j = some x)).map
          fun b : Bool => if b then M₁ else M₀).prod.map (Int.cast : ℤ → ℝ)).trace) =
        (fun x => Real.log (W * ((List.ofFn fun j => decide (v j = some x)).map
          fun b : Bool => if b then M₁ else M₀).prod.map (Int.cast : ℤ → ℝ)).trace) ↔ u = v := by
  obtain ⟨σ, hσ⟩ := hW
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, prod_injective,
    trace_mul_eq_iff hσ, fun l u v => ⟨fun h => ?_, fun h => h ▸ rfl⟩⟩
  have key (x : α) : (List.ofFn fun j => decide (u j = some x)) =
      List.ofFn fun j => decide (v j = some x) :=
    prod_injective <| (trace_mul_eq_iff hσ _ _).1 <|
      Real.log_injOn_pos (trace_mul_prod_pos hσ _) (trace_mul_prod_pos hσ _) (congrFun h x)
  funext j
  have hj (x : α) := congrFun (List.ofFn_injective (key x)) j
  cases hu : u j with
  | none =>
    cases hv : v j with
    | none => rfl
    | some y => simpa [hu, hv] using hj y
  | some y => simpa [hu, eq_comm] using hj y

end Matrix
