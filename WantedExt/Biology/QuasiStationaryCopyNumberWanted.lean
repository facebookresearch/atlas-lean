/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Quasi-stationary copy-number distribution under chromosome missegregation

The limiting copy-number distribution conditional on viability for a clonally expanding
population with per-copy missegregation probability `p`.
-/

@[expose] public section

namespace WantedExt.Biology.QuasiStationaryCopyNumberWanted

open scoped BigOperators

/-- The generator matrix `J` on viable copy numbers `{1, …, N}`, indexed by `Fin N`
with `i = k.val + 1`. Diagonal `-(k.val + 1)`; `((k.val + 1) / 2)` when
`|k.val - l.val| = 1` (a single missegregation); `0` otherwise. At the boundaries only
one off-diagonal entry is present; the missing mass is death. -/
noncomputable def missegJ (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j =>
    if i = j then -((i.val : ℝ) + 1)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then (((i.val : ℝ) + 1) / 2)
    else 0

/-- The viable-state transition matrix `M = 1 + p • J`. For `0 < p < 1 / N` the diagonal
`1 - i * p` is positive and the off-diagonals `i * p / 2` are nonnegative. -/
noncomputable def missegM (N : ℕ) (p : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 + p • missegJ N

/-- The polynomials `P_n` from the source: `P_0 = 1`, `P_1 = X + 1`, and for `n ≥ 2`,
`P_n = (X + n) * P_{n-1} - (n * (n - 1) / 4) * P_{n-2}`. -/
noncomputable def missegPoly : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X + 1
  | (n + 2) =>
    (Polynomial.X + Polynomial.C ((n : ℝ) + 2)) * missegPoly (n + 1)
      - Polynomial.C (((n : ℝ) + 2) * ((n : ℝ) + 1) / 4) * missegPoly n

/-- Unnormalized quasi-stationary weights `u_i = 2 ^ (i - 1) / i ! * P_{i-1}(α)` for
`i = k.val + 1`, so `u k = 2 ^ k.val / (k.val + 1)! * (P_{k.val}).eval α`. -/
noncomputable def missegU (N : ℕ) (α : ℝ) (k : Fin N) : ℝ :=
  ((2 : ℝ) ^ k.val) / (Nat.factorial (k.val + 1) : ℝ) * (missegPoly k.val).eval α

/-- Normalized quasi-stationary distribution `v = u / ∑ u`. Totalized division; the
theorem asserts the sum is positive. -/
noncomputable def missegV (N : ℕ) (α : ℝ) (k : Fin N) : ℝ :=
  missegU N α k / (∑ j, missegU N α j)

/-- **Quasi-stationary copy-number distribution under chromosome missegregation**
(Elizalde–Laughney–Bakhoum, Lemma 1, Theorem 2, Lemma 3, Eq. (3) and Theorem 4).
Follow one chromosome type along a random lineage: a cell with `i ∈ {1, …, N}` copies
has a daughter with `i - 1`, `i` or `i + 1` copies with probabilities `i * p / 2`,
`1 - i * p` and `i * p / 2`; `0` or more than `N` copies is dead (absorbing).
Assume `0 < p < 1 / N`, so with `N > 0` all viable rows of `M` are well defined.

Then with `P_N` the characteristic polynomial of `J` and `α` its largest root
(the largest eigenvalue of `J`), the largest eigenvalue of `M` is `1 + p * α`.
The limiting copy number conditional on viability does not depend on the founder
karyotype or on `p` and equals `v = u / ∑ u` with `u_i` as in `missegU`.
In the limit the viable count grows by `2 * (1 + p * α)` per generation for one
chromosome type, and by `2 * (1 + p * α) ^ 23` for `23` independent types and an
arbitrary founder karyotype `n : Fin 23 → Fin N`, with expected viable count
`2 ^ g * ∏ k, ∑ j, (M ^ g) (n k) j` at generation `g`.

The hypothesis `0 < N` is the source's `{1, …, N}` nonempty. The `N = 8` explicit
polynomial, mode, mean and mixing-time remarks on the page are examples and are not
formalized here.

Source: S. Elizalde, A. M. Laughney and S. F. Bakhoum, "A Markov chain for numerical
chromosomal instability in clonally expanding populations", PLoS Computational Biology
14 (2018), e1006447, https://doi.org/10.1371/journal.pcbi.1006447 (PMCID: PMC6150543). -/
public theorem_wanted quasiStationary_copyNumber (N : ℕ) (p : ℝ) (hN : 0 < N)
    (hp0 : 0 < p) (hpN : p < 1 / (N : ℝ)) :
  ∃ α : ℝ,
    (missegPoly N = (missegJ N).charpoly)
    ∧ IsGreatest {x : ℝ | (missegPoly N).eval x = 0} α
    ∧ IsGreatest {x : ℝ | ((missegM N p).charpoly).eval x = 0} (1 + p * α)
    ∧ (0 < ∑ j, missegU N α j)
    ∧ (∑ k, missegV N α k = 1)
    ∧ (∀ k : Fin N, 0 < missegV N α k)
    ∧ (Matrix.vecMul (missegV N α) (missegM N p) = (1 + p * α) • (missegV N α))
    ∧ (∀ i : Fin N, ∀ g : ℕ, 0 < ∑ k, (((missegM N p) ^ g) i k))
    ∧ (∀ i : Fin N, ∀ j : Fin N,
      Filter.Tendsto (fun g : ℕ => ((((missegM N p) ^ g) i j)
        / (∑ k, (((missegM N p) ^ g) i k)))) Filter.atTop (nhds (missegV N α j)))
    ∧ (∀ i : Fin N,
      Filter.Tendsto (fun g : ℕ => ((∑ k, (((missegM N p) ^ (g + 1)) i k))
        / (∑ k, (((missegM N p) ^ g) i k)))) Filter.atTop (nhds (1 + p * α)))
    ∧ (∀ i : Fin N,
      Filter.Tendsto (fun g : ℕ => (((2 : ℝ) ^ (g + 1)
        * (∑ k, (((missegM N p) ^ (g + 1)) i k)))
        / ((2 : ℝ) ^ g * (∑ k, (((missegM N p) ^ g) i k)))))
        Filter.atTop (nhds (2 * (1 + p * α))))
    ∧ (∀ n : Fin 23 → Fin N,
      Filter.Tendsto (fun g : ℕ => (((2 : ℝ) ^ (g + 1)
        * ∏ k, (∑ j, (((missegM N p) ^ (g + 1)) (n k) j)))
        / ((2 : ℝ) ^ g * ∏ k, (∑ j, (((missegM N p) ^ g) (n k) j)))))
        Filter.atTop (nhds (2 * (1 + p * α) ^ (23 : ℕ))))

end WantedExt.Biology.QuasiStationaryCopyNumberWanted
