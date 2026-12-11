/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Rank of an entrywise polynomial of a matrix product

For matrices `A : Matrix n R F` and `B : Matrix R m F` over a field and a polynomial `p`, the
matrix obtained by applying `p` to every entry of `A * B` has rank at most
`∑ c ∈ p.support, |R| ^ c`. Each monomial `(A * B) i j ^ c` factors through the index type
`Fin c → R`, so the entrywise polynomial factors through a sigma type of that cardinality.
-/

@[expose] public section

open Matrix Fintype Finset Polynomial

namespace Matrix

/-- Applying a polynomial `p` entrywise to a product `A * B` with finite columns and finite
inner dimension `R` (the row type need not be finite) gives a matrix of rank at most
`∑ c ∈ p.support, |R| ^ c`. -/
theorem rank_of_eval_mul_le_sum_card_pow {n m R : Type*} [Fintype m] [Fintype R]
    {F : Type*} [Field F] (A : Matrix n R F) (B : Matrix R m F) (p : F[X]) :
    (Matrix.of (fun i j => Polynomial.eval ((A * B) i j) p)).rank ≤
      ∑ c ∈ p.support, (Fintype.card R) ^ c := by
  let Mid := Σ (c : ↥p.support), (Fin (c : ℕ) → R)
  let A' : Matrix n Mid F := Matrix.of (fun i ⟨⟨c, _⟩, f⟩ => p.coeff c * ∏ t, A i (f t))
  let B' : Matrix Mid m F := Matrix.of (fun ⟨⟨c, _⟩, f⟩ j => ∏ t, B (f t) j)
  have hfact : Matrix.of (fun i j => Polynomial.eval ((A * B) i j) p) = A' * B' := by
    ext i j
    simp only [A', B', Mid, of_apply, Matrix.mul_apply]
    rw [Polynomial.eval_eq_sum, Polynomial.sum]
    conv_rhs => rw [show (∑ x : Mid, (p.coeff (↑x.1 : ℕ) * ∏ t, A i (x.2 t)) * ∏ t, B (x.2 t) j) =
      ∑ c : ↥p.support, ∑ f : (Fin (c : ℕ) → R),
        (p.coeff (c : ℕ) * ∏ t, A i (f t)) * ∏ t, B (f t) j from Fintype.sum_sigma _]
    rw [← Finset.sum_coe_sort p.support]
    congr 1; ext ⟨c, hc⟩
    simp only
    rw [show (∑ f : Fin c → R, (p.coeff c * ∏ t, A i (f t)) * ∏ t, B (f t) j) =
      p.coeff c * ∑ f : Fin c → R, (∏ t, A i (f t)) * ∏ t, B (f t) j from by
        rw [Finset.mul_sum]; congr 1; ext f; ring]
    congr 1
    conv_rhs => simp only [← Finset.prod_mul_distrib]
    rw [← Fin.prod_const c (∑ k, A i k * B k j)]
    exact Fintype.prod_sum (κ := fun _ => R) (fun _t k => A i k * B k j)
  rw [hfact]
  calc (A' * B').rank
      ≤ A'.rank := rank_mul_le_left A' B'
    _ ≤ Fintype.card Mid := rank_le_card_width A'
    _ = ∑ c ∈ p.support, (Fintype.card R) ^ c := by
        simp only [Mid, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
        exact Finset.sum_coe_sort p.support _

end Matrix
