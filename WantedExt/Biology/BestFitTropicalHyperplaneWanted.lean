/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

@[expose] public section

namespace WantedExt.Biology.BestFitTropicalHyperplaneWanted

open scoped BigOperators

noncomputable def tropicalDistance {e : ℕ} (u v : Fin e → ℝ) : ℝ :=
  sSup (Set.range fun i => u i - v i) - sInf (Set.range fun i => u i - v i)

def tropicalHyperplane {e : ℕ} (v : Fin e → ℝ) : Set (Fin e → ℝ) :=
  {x | ∃ i j : Fin e, i ≠ j ∧ x i - v i = x j - v j ∧
    ∀ k : Fin e, x k - v k ≤ x i - v i}

noncomputable def distanceToHyperplane {e : ℕ} (u v : Fin e → ℝ) : ℝ :=
  sInf (tropicalDistance u '' tropicalHyperplane v)

noncomputable def hyperplaneCost {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ)
    (v : Fin e → ℝ) : ℝ :=
  ∑ j : Fin e, distanceToHyperplane (A j) v

def permutationWeight {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ)
    (σ : Equiv.Perm (Fin e)) : ℝ :=
  ∑ i : Fin e, A i (σ i)

noncomputable def tropicalDeterminant {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ) : ℝ :=
  sSup (Set.range (permutationWeight A))

noncomputable def tropicalVolume {e : ℕ} (A : Matrix (Fin e) (Fin e) ℝ)
    (σ : Equiv.Perm (Fin e)) : ℝ :=
  tropicalDeterminant A - sSup (permutationWeight A '' {τ | τ ≠ σ})

noncomputable def spanningHyperplaneParameter {n : ℕ}
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (r : Fin (n + 2)) : Fin (n + 2) → ℝ :=
  fun k => -tropicalDeterminant (A.submatrix r.succAbove k.succAbove)

/-- **Best-fit tropical hyperplane and tropical volume.** Let `e = n + 2 ≥ 2` and let the
rows of `A` represent exactly `e` data points in `ℝ^e / ℝ1`. We use real representatives,
max-plus arithmetic, and `d_tr(u,v) = max_i (u_i - v_i) - min_i (u_i - v_i)`;
distance to a hyperplane is the infimum of this metric over its points. A hyperplane with
parameter `v` consists of the `x` for which `max_i (x_i - v_i)` is attained at least twice.
These definitions are unchanged by adding a constant to a representative.

For any maximizing permutation `σ`, tropical volume is `tdet A` minus the maximum weight
of a permutation different from `σ`; a tied competitor therefore gives volume zero.
The minimum, over all tropical hyperplanes, of the sum of distances from the rows of `A`
is `tvol A`. It is attained by the Stiefel hyperplane spanned by all rows except some row
`r`: its parameter at coordinate `k` is the negative tropical determinant of the matrix
obtained by deleting row `r` and column `k`. Repeated points and ties are allowed.
The dimension restriction ensures that hyperplanes and competing permutations exist.

Source: Ruriko Yoshida, Leon Zhang and Xu Zhang, "Tropical principal component analysis
and its application to phylogenetics", arXiv:1710.02682, Definition 3.1, Theorem 3.3 and
Lemma 3.4, https://doi.org/10.48550/arXiv.1710.02682; Bulletin of Mathematical Biology 81,
568–597, https://doi.org/10.1007/s11538-018-0493-4. -/
public theorem_wanted best_fit_tropical_hyperplane (n : ℕ)
    (A : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ) (σ : Equiv.Perm (Fin (n + 2)))
    (hσ : ∀ τ : Equiv.Perm (Fin (n + 2)), permutationWeight A τ ≤ permutationWeight A σ) :
    ∃ r : Fin (n + 2),
      hyperplaneCost A (spanningHyperplaneParameter A r) = tropicalVolume A σ ∧
        ∀ v : Fin (n + 2) → ℝ, tropicalVolume A σ ≤ hyperplaneCost A v

end WantedExt.Biology.BestFitTropicalHyperplaneWanted
