/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.Hadamard
public import Mathlib.Analysis.Real.Sqrt

/-!
# Soft scores for homogeneous binary Hadamard inner codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.4(1)–(2), p. 299. The exercise asks for a
Hadamard energy estimate and an application to RS soft-decision list decoding. Here exact
signed energy and sufficient clipped-weight inequalities are proved; a list decoder is not
constructed.
-/

@[expose] public section

namespace Cslib.CodingTheory.Hadamard

open Finset Matrix Real

variable {t : ℕ}

/-- **Signed soft score of a Hadamard symbol.**
For a natural $t$, put $q=2^t$. The message $a$ is a binary vector of length $t$ and the
received block $r$ is a binary word indexed by all $q$ such vectors. Subtract from $1/2$ the
fraction of positions where $r$ differs from the homogeneous Hadamard word of $a$. Larger
scores therefore mean greater agreement; these real scores need not be nonnegative.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.4(1)–(2), p. 299. -/
noncomputable def softScore (r : (Fin t → ZMod 2) → ZMod 2) (a : Fin t → ZMod 2) : ℝ :=
  1 / 2 - hammingDist r (encode a) / (2 : ℝ) ^ t

private abbrev Bits (s : ℕ) := Fin s → ZMod 2
private def sign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

private lemma sign_dot (v w : Bits t → ZMod 2) :
    (sign ∘ v) ⬝ᵥ (sign ∘ w) = (2 : ℝ) ^ t - 2 * hammingDist v w := by
  have bit (a b : ZMod 2) : sign a * sign b = 1 - 2 * (if a ≠ b then 1 else 0 : ℝ) := by
    have hb : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases hb a with rfl | rfl <;> rcases hb b with rfl | rfl <;> norm_num [sign]
  simp only [dotProduct, Function.comp_apply, bit, sum_sub_distrib, ← mul_sum, sum_boole,
    sum_const, card_univ, nsmul_eq_mul, mul_one, card_positions, Nat.cast_pow, Nat.cast_ofNat]
  rfl

private noncomputable def W (t : ℕ) : Matrix (Bits t) (Bits t) ℝ := fun a x ↦ sign (encode a x)

private lemma gram (t : ℕ) : (W t)ᵀ * W t = (2 : ℝ) ^ t • (1 : Matrix (Bits t) (Bits t) ℝ) := by
  ext a b
  have gramEntry : ((W t)ᵀ * W t) a b = (sign ∘ encode a) ⬝ᵥ (sign ∘ encode b) := by
    apply sum_congr rfl
    intro i _
    simp only [W, transpose_apply, encode_apply, Function.comp_apply, dotProduct_comm i]
  rw [gramEntry, sign_dot, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : a = b
  · subst b; simp
  · rw [ite_eq_right h, hammingDist_encode h, mul_zero]
    have ht : t ≠ 0 := by rintro rfl; exact h (Subsingleton.elim _ _)
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
    simp [pow_succ]; ring

/-- **Exact Hadamard score energy and its nonnegative counterpart.**
Take any binary received table $r$ on the $2^t$ positions of the homogeneous Hadamard code of
order $t\ge0$. For every binary message $a$ let $c_a$ be one half minus the relative Hamming
distance from $r$ to the encoding of $a$. Then $\sum_a c_a^2=1/4$. Replacing each score by
its positive part $\max(0,c_a)$ gives nonnegative weights of total squared weight at most $1/4$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.4(1), p. 299. The exercise asks to bound the sum
of squared signed scores by one. For the homogeneous binary Hadamard family the sum is proved
to equal 1/4, with at most that energy after clipping negative scores. -/
theorem softScore_parseval (r : (Fin t → ZMod 2) → ZMod 2) :
    (∑ a, softScore r a ^ 2) = 1 / 4 ∧ (∑ a, max 0 (softScore r a) ^ 2) ≤ 1 / 4 := by
  let f := sign ∘ r
  let q := (2 : ℝ) ^ t
  have hq : 0 < q := by positivity
  have hscore (a : Bits t) : (W t *ᵥ f) a = (2 * q) * softScore r a := by
    change (sign ∘ encode a) ⬝ᵥ (sign ∘ r) = _
    rw [sign_dot, hammingDist_comm, softScore]
    change q - 2 * _ = 2 * q * (1 / 2 - _ / q)
    field_simp
  have energy : (W t *ᵥ f) ⬝ᵥ (W t *ᵥ f) = q ^ 2 := calc
    _ = (f ᵥ* (W t)ᵀ) ⬝ᵥ (W t *ᵥ f) := by rw [vecMul_transpose]
    _ = f ⬝ᵥ ((W t)ᵀ * W t) *ᵥ f := by rw [← dotProduct_mulVec, mulVec_mulVec]
    _ = q ^ 2 := by
      rw [gram, smul_mulVec, one_mulVec, dotProduct_smul, sign_dot r r, hammingDist_self]
      simp [q, sq]
  have he : (2 * q) ^ 2 * (∑ a, softScore r a ^ 2) = q ^ 2 := by
    simpa only [dotProduct, hscore, ← sq, mul_pow, ← mul_sum] using energy
  have exactEnergy : (∑ a, softScore r a ^ 2) = 1 / 4 := by
    apply (mul_left_cancel₀ (show (2 * q) ^ 2 ≠ 0 by positivity))
    rw [he]; ring
  refine ⟨exactEnergy, ?_⟩
  rw [← exactEnergy]
  refine sum_le_sum fun a _ ↦ ?_
  rcases le_total 0 (softScore r a) with h | h
  · simp [max_eq_right h]
  · simp [max_eq_left h, sq_nonneg]

/-- **Clipped Hadamard scores meet the outer weighted-agreement criterion.**
Let $N>0$ outer positions have a finite alphabet in bijection $\phi$ with binary vectors of
length $t$. Let $u$ be any transmitted outer word and encode each of its symbols using the
homogeneous Hadamard code. Let $r$ contain the $N$ received blocks. Write $\rho$ for the
fraction of all $N2^t$ binary positions in disagreement. Assign to each pair $(i,a)$ the
nonnegative weight $w_{ia}=\max(0,1/2-\delta(r_i,\mathrm{Had}(\phi(a))))$, where $\delta$ is
the relative distance in one block. The score $S=\sum_i w_{i,u_i}$ satisfies
$S\ge N(1/2-\rho)$, and the squared weight $B=\sum_{i,a}w_{ia}^2$ satisfies $B\le N/4$.
For any real multiplier $d\ge0$, the condition $\rho<(1-\sqrt{d/N})/2$ implies $S^2>dB$.
In particular, at outer dimension $k\ge1$, even $\rho\le1/2-\sqrt{k/N}$ gives $S^2>2(k-1)B$.
Here $k-1$ is nonnegative. This certifies the outer weighted score with slack, not a decoder.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §14.4, Exercise 14.4(2), p. 299. The exercise asks to list-decode
the full-length RS–Hadamard concatenation by soft decisions. Here clipping the scores gives
S²>dB under a finite error condition for arbitrary transmitted outer words and specializes to
d=2(k−1); no decoding algorithm is asserted. -/
theorem clipped_blocks {A : Type*} [Fintype A] {N : ℕ} (hN : 0 < N)
    (φ : A ≃ (Fin t → ZMod 2)) (r : Fin N → (Fin t → ZMod 2) → ZMod 2) (u : Fin N → A) :
    let w (i : Fin N) (a : A) := max 0 (softScore (r i) (φ a))
    let ρ := (hammingDist (Function.uncurry r) (fun p ↦ encode (φ (u p.1)) p.2) : ℝ) /
      (N * (2 : ℝ) ^ t)
    let S := ∑ i, w i (u i)
    let B := ∑ i, ∑ a, w i a ^ 2
    (∀ i a, 0 ≤ w i a) ∧ N * (1 / 2 - ρ) ≤ S ∧ B ≤ N / 4 ∧
      (∀ d : ℝ, 0 ≤ d → ρ < (1 - √(d / N)) / 2 → d * B < S ^ 2) ∧
      ∀ k : ℕ, 0 < k → ρ ≤ 1 / 2 - √((k : ℝ) / N) → 2 * ((k : ℝ) - 1) * B < S ^ 2 := by
  intro w ρ S B
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let q := (2 : ℝ) ^ t
  have hq : 0 < q := by positivity
  have herr : hammingDist (Function.uncurry r) (fun p ↦ encode (φ (u p.1)) p.2) =
      ∑ i, hammingDist (r i) (encode (φ (u i))) := by
    simp only [hammingDist, card_filter, Fintype.sum_prod_type, Function.uncurry_apply_pair]
    apply sum_congr rfl; intro i _; apply sum_congr rfl; intro j _
    exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hs : N * (1 / 2 - ρ) ≤ S := by
    refine le_trans ?_ (sum_le_sum (s := univ) fun i _ ↦ le_max_right 0 (softScore (r i) (φ (u i))))
    apply le_of_eq
    simp only [ρ, herr, Nat.cast_sum, softScore, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul]
    field_simp
  have hb : B ≤ N / 4 := calc
    B ≤ ∑ _ : Fin N, (1 / 4 : ℝ) := by
      apply sum_le_sum
      intro i _
      exact (φ.sum_comp (fun a ↦ max 0 (softScore (r i) a) ^ 2)).le.trans (softScore_parseval _).2
    _ = _ := by simp; ring
  have criterion (d : ℝ) (hd : 0 ≤ d) (h : ρ < (1 - √(d / N)) / 2) : d * B < S ^ 2 := by
    let z := √((d : ℝ) / N)
    have hz : 0 ≤ z := sqrt_nonneg _
    have hsq : z ^ 2 * N = d := (eq_div_iff hn.ne').mp (sq_sqrt (by positivity))
    have hlt : N * z / 2 < S := lt_of_lt_of_le (by nlinarith [mul_pos hn (show 0 < 1 - 2 * ρ - z by
      dsimp [z]; linarith)]) hs
    have hlow : 0 ≤ N * z / 2 := by positivity
    have bound := (sq_lt_sq₀ hlow (hlow.trans hlt.le)).mpr hlt
    calc (d : ℝ) * B ≤ d * (N / 4) := mul_le_mul_of_nonneg_left hb (by positivity)
         _ = (N * z / 2) ^ 2 := by rw [← hsq]; ring
         _ < S ^ 2 := bound
  refine ⟨fun _ _ ↦ le_max_left _ _, hs, hb, criterion, fun k hk hr ↦ ?_⟩
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : 0 ≤ 2 * ((k : ℝ) - 1) := by linarith
  apply criterion _ hpos
  have hlt : √(2 * ((k : ℝ) - 1) / N) < 2 * √((k : ℝ) / N) := by
    apply (sq_lt_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, sq_sqrt (div_nonneg hpos hn.le), sq_sqrt (by positivity)]
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hn]
    linarith
  linarith


end Cslib.CodingTheory.Hadamard
