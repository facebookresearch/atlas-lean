/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FloorCeilingSums
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Tverberg sums of constant tuples

For a constant tuple, every subset of a given size contributes the same term.
Grouping by size gives a binomially weighted sum.
-/

namespace MetaMathlibExt

/-- **Tverberg's sum of a constant tuple.** For any rounding function `F`, constant integer
coordinate `a`, natural modulus `m` and integer shift `k`, the contribution of subsets of size `j`
is the term at numerator `k + j * a` weighted by the sign and the binomial coefficient. -/
public theorem tverbergSum_const_eq_sum (ℓ : ℕ) (F : ℝ → ℤ) (a : ℤ) (m : ℕ) (k : ℤ) :
    tverbergSum F (fun _ : Fin ℓ => a) m k =
      ∑ j ∈ Finset.range (ℓ + 1), (ℓ.choose j : ℤ) *
        ((-1) ^ (ℓ - j) * F (((k + (j : ℤ) * a : ℤ) : ℝ) / m)) := by
  unfold tverbergSum
  rw [← Finset.powerset_univ, Finset.sum_powerset]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_powersetCard j (Finset.univ : Finset (Fin ℓ))
      (fun d => (-1 : ℤ) ^ (ℓ - d) * F (((k + (d : ℤ) * a : ℤ) : ℝ) / m)))

end MetaMathlibExt
