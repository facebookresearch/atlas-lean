/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Multinomial
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Mixed falling-factorial moments of a multinomial histogram

Removing `k i` observations from each cell turns its falling factorial into the ratio of two
factorials. The remaining histogram has `n - ∑ i, k i` observations. This gives the unbiased
monomial substitution of Ragsdale and Gravel, *Molecular Biology and Evolution* 37 (2020),
923–932, equation (5), https://doi.org/10.1093/molbev/msz265.
-/

public section

namespace ProbabilityTheory

open Finset

variable {ι : Type*} [Fintype ι]

private theorem factorial_add_eq (a b : ℕ) :
    ((a + b).factorial : ℝ) = (a.factorial : ℝ) * (a + b).descFactorial b := by
  exact_mod_cast (by simpa using
    (Nat.factorial_mul_descFactorial (Nat.le_add_left b a)).symm :
    (a + b).factorial = a.factorial * (a + b).descFactorial b)

private theorem shift_factorial_mass (p : ι → ℝ) (y k : ι → ℕ) {m d : ℕ}
    (hy : ∑ i, y i = m) (hk : ∑ i, k i = d) :
    ((∏ i, (((y + k) i).descFactorial (k i) : ℝ)) / (m + d).descFactorial d) *
        multinomialReal (m + d) p (y + k) = (∏ i, p i ^ k i) * multinomialReal m p y := by
  have hsum : ∑ i, (y + k) i = m + d := by simp [sum_add_distrib, hy, hk]
  rw [multinomialReal_eq_factorial_div hsum, multinomialReal_eq_factorial_div hy]
  simp only [Pi.add_apply, pow_add, prod_mul_distrib]
  simp_rw [factorial_add_eq]
  rw [prod_mul_distrib]
  have hd : ((m + d).descFactorial d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.le_add_left d m)).ne'
  have hcount : (∏ i, ((y i + k i).descFactorial (k i) : ℝ)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.le_add_left (k i) (y i))).ne'
  field_simp

/-- Let `kᵢ` be the multiplicity of cell `i`, `d = ∑ᵢ kᵢ ≤ n`, and `(m)ᵣ` the falling factorial.
For real weights `p` with `∑ᵢ pᵢ = 1`, the normalized mixed factorial moment satisfies
`∑_{x : ∑ᵢ xᵢ = n} [(∏ᵢ (xᵢ)_{kᵢ}) / (n)_d] multinomialReal(n, p, x) = ∏ᵢ pᵢ^{kᵢ}`.
For nonnegative `p` this sum is an expectation, including when some cells have zero probability. -/
theorem sum_descFactorial_div_mul_multinomialReal [DecidableEq ι] {n d : ℕ}
    (k : ι → ℕ) (hk : ∑ i, k i = d) (hd : d ≤ n) {p : ι → ℝ} (hp : ∑ i, p i = 1) :
    ∑ x ∈ piAntidiag univ n, ((∏ i, ((x i).descFactorial (k i) : ℝ)) / n.descFactorial d) *
        multinomialReal n p x = ∏ i, p i ^ k i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [add_comm d m]
  calc
    _ = ∑ y ∈ piAntidiag univ m, (∏ i, p i ^ k i) * multinomialReal m p y := by
      symm
      refine sum_bij_ne_zero (fun y _ _ => y + k) ?_ ?_ ?_ ?_
      · intro y hy _
        simpa [sum_add_distrib, hk] using (mem_piAntidiag.mp hy).1
      · intro y _ _ z _ _ h
        exact add_right_cancel h
      · intro x hx hne
        have hle (i : ι) : k i ≤ x i := by
          by_contra! h
          have hz := prod_eq_zero (mem_univ i) (f := fun j => ((x j).descFactorial (k j) : ℝ))
            (by exact_mod_cast Nat.descFactorial_of_lt h)
          simp [hz] at hne
        let y := x - k
        have hy : y + k = x := funext fun i => Nat.sub_add_cancel (hle i)
        have hsum := (mem_piAntidiag.mp hx).1
        rw [← hy] at hsum
        simp only [Pi.add_apply, sum_add_distrib, hk, Nat.add_right_cancel_iff] at hsum
        have hym : y ∈ piAntidiag univ m := by simpa using hsum
        refine ⟨y, hym, ?_, hy⟩
        rwa [← shift_factorial_mass p y k hsum hk, hy]
      · intro y hy _
        exact (shift_factorial_mass p y k (mem_piAntidiag.mp hy).1 hk).symm
    _ = _ := by rw [← mul_sum, sum_multinomialReal hp, mul_one]

private def matchEquiv {d n : ℕ} (s : Fin n → ι) (w : Fin d → ι) :
    {e : Fin d ↪ Fin n // ∀ j, s (e j) = w j} ≃
      ((i : ι) → {j // w j = i} ↪ {l // s l = i}) where
  toFun e i := ⟨fun j => ⟨e.val j.val, (e.property _).trans j.property⟩,
    fun _ _ h => Subtype.ext (e.val.injective (congrArg Subtype.val h))⟩
  invFun F := ⟨(Equiv.sigmaFiberEquiv w).symm.toEmbedding |>.trans
    ((Function.Embedding.refl ι).sigmaMap F) |>.trans (Equiv.sigmaFiberEquiv s).toEmbedding,
    fun j => (F (w j) ⟨j, rfl⟩).property⟩
  left_inv _ := rfl
  right_inv F := by
    funext i
    ext ⟨j, hj⟩
    subst i
    rfl

/-- The number of embeddings `e : Fin d ↪ Fin n` with `s (e j) = w j` for every position `j`
is `∏ᵢ (Nᵢ)_{kᵢ}`, where `Nᵢ` counts occurrences of `i` in the sample `s` and `kᵢ` counts them
in the word `w`. Each cell supplies an ordered choice of `kᵢ` distinct positions. -/
theorem card_embedding_comp_eq_prod_descFactorial [DecidableEq ι] {n d : ℕ} (s : Fin n → ι)
    (w : Fin d → ι) :
    Fintype.card {e : Fin d ↪ Fin n // ∀ j, s (e j) = w j} =
      ∏ i, (#{j | s j = i}).descFactorial (#{j | w j = i}) := by
  rw [Fintype.card_congr (matchEquiv s w)]
  simp [Fintype.card_pi, Fintype.card_subtype]

/-- For a fixed sample, the fraction of ordered draws of distinct individuals matching a word
`w` is the product of cell falling factorials divided by `n.descFactorial d`, for word length `d`.
This is a probability when `d ≤ n`; for `d > n` both sides are zero by convention. -/
theorem fraction_matching_ordered_draws [DecidableEq ι] {n d : ℕ} (s : Fin n → ι)
    (w : Fin d → ι) :
    (Fintype.card {e : Fin d ↪ Fin n // ∀ j, s (e j) = w j} : ℝ) /
        Fintype.card (Fin d ↪ Fin n) =
      (∏ i, ((#{j | s j = i}).descFactorial (#{j | w j = i}) : ℝ)) / n.descFactorial d := by
  rw [card_embedding_comp_eq_prod_descFactorial]
  simp

end ProbabilityTheory
