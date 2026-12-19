/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.FerrersRankPolynomial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

namespace Matrix.FerrersRankPolynomialTests

open Polynomial
open scoped Polynomial

private abbrev K := ZMod 2
private noncomputable abbrev P (m : ℕ) (h : Fin 3 → ℕ) (r : ℕ) :=
  Nat.card {A : Matrix (Fin m) (Fin 3) K // (∀ i j, h j ≤ i.val → A i j = 0) ∧ A.rank = r}

-- Shifts [0,−1,0] and [0,0,−1] give the same distribution even in different rectangles.
example : ∀ r, P 2 ![0,0,2] r = P 1 ![0,1,1] r := by
  apply (ferrers_rank_counts_eq_iff_shifts K 2 1 3 ![0,0,2] ![0,1,1] (by decide) (by decide)
    (by decide) (by decide)).mpr
  decide

-- Equal area is insufficient: three squares in one column do not have the staircase distribution.
example : ¬∀ r, P 3 ![0,0,3] r = P 3 ![0,1,2] r := by
  intro he
  have hs := (ferrers_rank_counts_eq_iff_shifts K 3 3 3 ![0,0,3] ![0,1,2] (by decide) (by decide)
    (by decide) (by decide)).mp he
  exact (by decide : ¬(Finset.univ.val.map (fun i : Fin 3 => ((![0,0,3] i : ℕ) : ℤ) - i.val)) =
    Finset.univ.val.map (fun i : Fin 3 => ((![0,1,2] i : ℕ) : ℤ) - i.val)) hs

-- The staircase has a triple root at 1 in the rank polynomial, not just a single distinct root.
example : (∑ k ∈ Finset.range 4, (P 3 ![0,1,2] (3-k) : ℚ[X]) *
    ∏ j ∈ Finset.range k, (1-X*C ((2 : ℚ)^j))) = (8 : ℚ[X])*(1-X)^3 := by
  have he := ferrers_rank_polynomial K 3 3 ![0,1,2] (by decide) (by decide)
  rw [Nat.card_eq_fintype_card (α := K), ZMod.card] at he
  refine he.trans ?_
  simp [Fin.prod_univ_succ, Fin.isValue, Fin.val_succ, map_ofNat]; ring

end Matrix.FerrersRankPolynomialTests
