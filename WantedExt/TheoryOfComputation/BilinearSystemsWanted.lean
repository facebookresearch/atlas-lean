/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.BilinearGrowth
public import Mathlib.Topology.Order.LiminfLimsup

@[expose] public section

set_option autoImplicit false

namespace BilinearSystemsWanted

open BilinearGrowth

/-- The coefficient `c_{ijk}` of the bilinear operation of `S` in the standard coordinate basis:
coordinate `k` of the product of the `i`-th and `j`-th basis vectors. -/
noncomputable def coefficient {ι : Type*} [Fintype ι] [DecidableEq ι] (S : System ι)
    (i j k : ι) : ℝ :=
  S.mul (Pi.single i 1) (Pi.single j 1) k

/-- The vectors obtained by evaluating the bracketings of exactly `n` copies of the starting
vector of `S`. -/
def combinations {ι : Type*} [Fintype ι] (S : System ι) (n : ℕ) : Set (ι → ℝ) :=
  {v | ∃ t : BinaryTree Unit, t.numLeaves = n ∧ S.eval t = v}

/-- Every coefficient of the operation of `S` and every entry of its starting vector is a
rational number. -/
def RationalData {ι : Type*} [Fintype ι] [DecidableEq ι] (S : System ι) : Prop :=
  (∀ i j k, ∃ q : ℚ, coefficient S i j k = (q : ℝ)) ∧ (∀ k, ∃ q : ℚ, S.seed k = (q : ℝ))

/-- **Bilinear systems, their combinations, and their growth rate.** For a bilinear system `S`
on `ℝ^d` with `d > 0`, the operation is the coefficient sum
`(x · y)_k = ∑_{i,j} c_{ijk} x_i y_j`. For every `n`, the combinations of `n + 1` copies of the
starting vector form a finite nonempty set, every bracketing with `n + 1` leaves has `n`
internal nodes, and `largestEntry S n` is the greatest of their entries. The operation preserves
nonnegativity, with a nonnegative starting vector, exactly when all coefficients and the
starting vector are nonnegative. The data are rational exactly when there are rational
coefficients and a rational starting vector representing them. `S` can produce the zero vector
exactly when some combination of a positive number of starting vectors is zero. In the
nonnegative setting the roots `rootEntry S n` are bounded above and the growth rate is
nonnegative; in the positive setting the roots converge to the growth rate.

Source: Vuong Bui, "Growth of bilinear maps III: Decidability", Theoretical Computer Science
1056 (2025), article 115515, doi:10.1016/j.tcs.2025.115515; arXiv:2201.09850v3, Section 1,
https://arxiv.org/abs/2201.09850v3. -/
theorem_wanted bilinear_systems_growth_rate {d : ℕ} [NeZero d] (S : System (Fin d)) :
    (∀ (x y : Fin d → ℝ) (k : Fin d),
      S.mul x y k = ∑ i : Fin d, ∑ j : Fin d, coefficient S i j k * x i * y j) ∧
    (∀ n : ℕ,
      (combinations S (n + 1)).Finite ∧ (combinations S (n + 1)).Nonempty ∧
      (∀ t : BinaryTree Unit, t.numLeaves = n + 1 → t.numNodes = n) ∧
      IsGreatest (↑(S.entries n) : Set ℝ) (S.largestEntry n)) ∧
    (S.IsNonnegative ↔ (∀ i j k, 0 ≤ coefficient S i j k) ∧ ∀ k, 0 ≤ S.seed k) ∧
    (RationalData S ↔
      ∃ (c : Fin d → Fin d → Fin d → ℚ) (s : Fin d → ℚ),
        (∀ i j k, coefficient S i j k = (c i j k : ℝ)) ∧ (∀ k, S.seed k = (s k : ℝ))) ∧
    (S.CanProduceZero ↔ ∃ n : ℕ, 0 < n ∧ (0 : Fin d → ℝ) ∈ combinations S n) ∧
    (S.IsNonnegative →
      BddAbove (Set.range S.rootEntry) ∧ 0 ≤ S.growthRate ∧
      (S.IsPositive → Filter.Tendsto S.rootEntry Filter.atTop (nhds S.growthRate)))

end BilinearSystemsWanted
