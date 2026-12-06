/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Factorization.NMF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Frobenius-norm non-negative factorization of a mutation catalogue

The 96 somatic single-base substitution classes combine six substitutions (C>A, C>G, C>T,
T>A, T>C, T>G) with the four possible bases at each immediately flanking position. For finitely
many samples and a fixed number of signatures, the model fits the catalogue of observed counts
by a product of entrywise nonnegative signature and exposure matrices. The fit minimizes half
of the squared Frobenius norm of the signed residual. It does not constrain the signature
columns to be normalized and does not model rank selection or the fitting algorithm.

## References

* Serena Nik-Zainal, Ludmil B Alexandrov, David C Wedge, et al.,
  *Mutational Processes Molding the Genomes of 21 Breast Cancers*, Cell 149 (2012), 979–993,
  Extended Experimental Procedures, “Nonnegative Matrix Factorization” (the two displayed
  formulas for `A = WH + U` and the minimization, and the following paragraph defining the
  96 classes). <https://doi.org/10.1016/j.cell.2012.04.024>
* Daniel D. Lee and H. Sebastian Seung, *Learning the parts of objects by non-negative matrix
  factorization*, Nature 401 (1999), 788–791 (background on NMF).
  <https://doi.org/10.1038/44565>
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.MutationCatalogueFit

open Cslib.MachineLearning.NMF

local notation "SBS96" => Fin 6 × Fin 4 × Fin 4

/-- **Frobenius-norm non-negative factorization of a mutation catalogue.** The rows of the
natural-count matrix `A` index the six substitutions (C>A, C>G, C>T, T>A, T>C, T>G) and their
immediate 5′ and 3′ flanking bases (A, C, G, T in each coordinate); its columns index `samples`
samples. At fixed inner dimension `k`, the columns of `W` give nonnegative signature weights,
and the rows of `H` give nonnegative exposures to those signatures. The real-cast counts equal
`W * H + U`, with signed residual `U` and reconstruction `(W * H) i m = ∑ j, W i j * H j m`.
The pair minimizes `½ ‖A - W * H‖²_F` over all entrywise nonnegative pairs of these dimensions;
no column normalization or exact rank is imposed. Empty index sets are allowed: at `k = 0` the
mixture is zero, and with no samples the loss is zero.

Source: Nik-Zainal, Alexandrov, Wedge et al., *Mutational Processes Molding the Genomes of
21 Breast Cancers*, Extended Experimental Procedures, “Nonnegative Matrix Factorization”. -/
def IsMutationCatalogueFit {samples k : ℕ} (A : Matrix SBS96 (Fin samples) ℕ)
    (W : Matrix SBS96 (Fin k) ℝ) (H : Matrix (Fin k) (Fin samples) ℝ)
    (U : Matrix SBS96 (Fin samples) ℝ) : Prop :=
  (∀ i j, 0 ≤ W i j) ∧ (∀ j m, 0 ≤ H j m) ∧
    A.map (fun x => (x : ℝ)) = W * H + U ∧
    ∀ (W' : Matrix SBS96 (Fin k) ℝ) (H' : Matrix (Fin k) (Fin samples) ℝ),
      (∀ i j, 0 ≤ W' i j) → (∀ j m, 0 ≤ H' j m) →
      objective (A.map (fun x => (x : ℝ))) W H / 2 ≤
        objective (A.map (fun x => (x : ℝ))) W' H' / 2

variable {samples k : ℕ} {A : Matrix SBS96 (Fin samples) ℕ}
    {W : Matrix SBS96 (Fin k) ℝ} {H : Matrix (Fin k) (Fin samples) ℝ}
    {U : Matrix SBS96 (Fin samples) ℝ}

/-- **Entrywise criterion for a catalogue fit.** A fit is equivalent to nonnegative factors,
the observed count in each cell equalling the sum of its signature contributions plus its
residual, and optimality for the unscaled squared Frobenius loss among nonnegative factors. -/
theorem isMutationCatalogueFit_iff : IsMutationCatalogueFit A W H U ↔
    (∀ i j, 0 ≤ W i j) ∧ (∀ j m, 0 ≤ H j m) ∧
      (∀ i m, (A i m : ℝ) = (∑ j, W i j * H j m) + U i m) ∧
      ∀ (W' : Matrix SBS96 (Fin k) ℝ) (H' : Matrix (Fin k) (Fin samples) ℝ),
        (∀ i j, 0 ≤ W' i j) → (∀ j m, 0 ≤ H' j m) →
        objective (A.map (fun x => (x : ℝ))) W H ≤
          objective (A.map (fun x => (x : ℝ))) W' H' := by
  have hentries : A.map (fun x => (x : ℝ)) = W * H + U ↔
      ∀ i m, (A i m : ℝ) = (∑ j, W i j * H j m) + U i m := by
    constructor
    · intro h i m
      simpa only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply] using
        congrArg (fun B : Matrix SBS96 (Fin samples) ℝ => B i m) h
    · intro h
      ext i m
      simpa only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply] using h i m
  simp only [IsMutationCatalogueFit, hentries,
    div_le_div_iff_of_pos_right (show (0 : ℝ) < 2 by norm_num)]

/-- **Loss from the residual.** If the real-cast catalogue is the reconstruction plus `U`,
its unscaled squared Frobenius loss is the sum of the squares of the entries of `U`. -/
theorem objective_eq_sum_residual_sq (h : A.map (fun x => (x : ℝ)) = W * H + U) :
    objective (A.map (fun x => (x : ℝ))) W H = ∑ i, ∑ m, (U i m) ^ 2 := by
  simp only [objective, h, Matrix.add_apply, add_sub_cancel_left]

/-- **Exact reconstruction is an optimal fit.** Entrywise nonnegative factors that reconstruct
the real-cast catalogue exactly attain the minimum with zero residual. -/
theorem IsMutationCatalogueFit.of_exact_reconstruction
    (hW : ∀ i j, 0 ≤ W i j) (hH : ∀ j m, 0 ≤ H j m)
    (h : A.map (fun x => (x : ℝ)) = W * H) : IsMutationCatalogueFit A W H 0 := by
  have h₀ : A.map (fun x => (x : ℝ)) = W * H + 0 := h.trans (add_zero _).symm
  refine isMutationCatalogueFit_iff.mpr ⟨hW, hH, ?_, fun W' H' _ _ => ?_⟩
  · intro i m
    simpa only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply] using
      congrArg (fun B : Matrix SBS96 (Fin samples) ℝ => B i m) h₀
  · rw [objective_eq_sum_residual_sq h₀]
    simpa using objective_nonneg (A.map (fun x => (x : ℝ))) W' H'

/-- **Existence of a catalogue fit.** For any catalogue of natural counts and any fixed number
of signatures, including zero, the Frobenius minimum is attained by nonnegative factors with
a signed residual. -/
theorem exists_mutationCatalogueFit (A : Matrix SBS96 (Fin samples) ℕ) (k : ℕ) :
    ∃ (W : Matrix SBS96 (Fin k) ℝ) (H : Matrix (Fin k) (Fin samples) ℝ)
      (U : Matrix SBS96 (Fin samples) ℝ), IsMutationCatalogueFit A W H U := by
  obtain ⟨W, H, hW, hH, hmin⟩ := exists_minimizer (k := Fin k) (A.map (fun x => (x : ℝ)))
  refine ⟨W, H, A.map (fun x => (x : ℝ)) - W * H,
    isMutationCatalogueFit_iff.mpr ⟨hW, hH, ?_, hmin⟩⟩
  intro i m
  simp only [Matrix.sub_apply, Matrix.map_apply, ← Matrix.mul_apply, add_sub_cancel]

end Domains.Biology.CancerGenomics.MutationCatalogueFit
