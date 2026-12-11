/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RotationMap
public import MathlibExt.Combinatorics.SimpleGraph.ExpanderChernoff
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

namespace WantedExt.TheoryOfComputation

open Finset
open MathlibExt.Combinatorics

/-- The uniformly seeded walk on a supplied rotation map. For a seed
`ω : Fin (r + b * t) → Bool`, the walk `v : Fin (t + 1) → (Fin r → Bool)` is defined by
`v 0 = fun i : Fin r => ω ⟨i.val, _⟩` (the first `r` bits choose the start vertex),
edge labels `ℓ j = fun i : Fin b => ω ⟨r + b * j.val + i.val, _⟩` for `j : Fin t`
(each later block of `b` bits chooses an edge label), and the rotation-map walk
`v j = ((List.ofFn ℓ).take j.val).foldl (fun v l => (G.rot (v, l)).1) (v 0)`,
i.e. `v 0 = start` and `v (j + 1) = (G.rot (v j, ℓ j)).1`. -/
def expanderCoinWalk {r b : ℕ}
    (G : RotationMap (Fin r → Bool) (Fin b → Bool)) (t : ℕ)
    (ω : Fin (r + b * t) → Bool) : Fin (t + 1) → (Fin r → Bool) :=
  let start : Fin r → Bool := fun i => ω ⟨i.val, by omega⟩
  let labels : Fin t → (Fin b → Bool) := fun j i =>
    ω ⟨r + b * j.val + i.val, by
      have h : b * j.val + b ≤ b * t := by
        simpa only [Nat.mul_succ] using
          Nat.mul_le_mul_left b (Nat.succ_le_of_lt j.isLt)
      omega⟩
  fun j => ((List.ofFn labels).take j.val).foldl
    (fun v label => (G.rot (v, label)).1) start

/-- Majority of the algorithm's answers at all visited vertices, with ties resolved to `true`. -/
def expanderWalkMajority {X : Type*} {r b : ℕ}
    (G : RotationMap (Fin r → Bool) (Fin b → Bool))
    (A : X → (Fin r → Bool) → Bool) (x : X) (t : ℕ)
    (ω : Fin (r + b * t) → Bool) : Bool :=
  decide (t + 1 ≤ 2 * (univ.filter fun j : Fin (t + 1) =>
    A x (expanderCoinWalk G t ω j) = true).card)

/-- **Randomness-efficient BPP error reduction via expander walks.** There is an absolute
positive integer `c` such that majority voting on `c * k + 1` visited vertices reduces
two-sided error at most `1/3` to at most `2⁻ᵏ`. The explicit sampler uses exactly
`r + b * (c * k) = r + (b * c) * k` uniform bits on a supplied spectral rotation map with
`2^r` vertices, degree `2^b`, and spectral parameter at most `1/10`. Fixing `b` independently
of `r` and `k` gives `r + O(k)` random bits. For positive `k` the number of calls to `A` is
at most `(c + 1) * k`; `k = 0` uses the original algorithm once. Rotation maps allow loops
and parallel edges, so the formulation also covers the smallest coin spaces. This is the
exact-instance formulation for any explicitly supplied expander; the walk is computed by
its rotation function. The error probabilities are counts over uniform Boolean seeds.

For input-dependent coin length, apply the statement separately to inputs of each length
`n`, with `X` the type of inputs of length `n` and `r = r(n)`. For an expander on `2^r'`
vertices with `r ≤ r'`, apply it with coin dimension `r'` and the algorithm that reads only
the first `r` coordinates. Each original seed has `2^(r' - r)` extensions, so the bad-set
density is unchanged. If `r' ≤ r + a` for an absolute constant `a`, the seed cost is at most
`r + a + (b * c) * k`, hence `r + O(1) + O(k)` for fixed `b`.

Sources: R. Impagliazzo and D. Zuckerman, "How to recycle random bits", FOCS (1989),
pp. 248–253, https://doi.org/10.1109/SFCS.1989.63486; S. Hoory, N. Linial, and A. Wigderson,
"Expander graphs and their applications", Bull. Amer. Math. Soc. 43(4) (2006),
Section 3.3.1, https://doi.org/10.1090/S0273-0979-06-01126-8. -/
theorem_wanted bpp_error_reduction_via_expander_walks :
    ∃ c : ℕ, 0 < c ∧ ∀ (b r : ℕ)
      (G : RotationMap (Fin r → Bool) (Fin b → Bool)),
      G.IsNDLambdaGraph (1 / 10) →
      ∀ (X : Type) (A : X → (Fin r → Bool) → Bool) (L : X → Bool),
        (∀ x, ((univ.filter fun ω : Fin r → Bool => A x ω ≠ L x).card : ℝ) /
          (2 : ℝ) ^ r ≤ 1 / 3) →
        ∀ (x : X) (k : ℕ),
          ((univ.filter fun ω : Fin (r + b * (c * k)) → Bool =>
            expanderWalkMajority G A x (c * k) ω ≠ L x).card : ℝ) /
              (2 : ℝ) ^ (r + b * (c * k)) ≤ 1 / (2 : ℝ) ^ k

end WantedExt.TheoryOfComputation
