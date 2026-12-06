/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Barycentric weights for equispaced points (wanted)

For `n ≥ 1` and the equispaced nodes `x_j = a + j * (b - a) / n`, `j = 0, …, n`, on an
interval `[a, b]` with `a < b`, the barycentric weights (`Lagrange.nodalWeight`) are a common
factor times `w_j = (-1) ^ j * n.choose j`. Dropping that factor leaves the second barycentric
formula (`Lagrange.eval_interpolate_not_at_node'`) unchanged, so the simplified weights do not
depend on `a` and `b`. The ratio `max_j |w_j| / min_j |w_j|` equals `n.choose (n / 2)` and is
of order `2 ^ n / √n`.

## References

* J.-P. Berrut and L. N. Trefethen, *Barycentric Lagrange Interpolation*, *SIAM Review*
  **46** (2004), 501–517, §5, the formula `w_j = (-1) ^ (n - j) * C(n, j) / (h ^ n * n!)` for
  spacing `h`, its simplification (5.1), and the discussion after it.
  https://people.maths.ox.ac.uk/trefethen/barycentric.pdf
-/

@[expose] public section

open Finset Filter Asymptotics
open scoped BigOperators

namespace WantedExt.Analysis.EquispacedBarycentricWeightsWanted

/-- **Barycentric weights for equispaced points.** For `n ≥ 1` and the `n + 1` equispaced nodes
`x_j = a + j * (b - a) / n` on a real interval `[a, b]` with `a < b`, the raw nodal weight
(`Lagrange.nodalWeight`) at `j ≤ n` is `(-1) ^ (n - j) * n.choose j / (h ^ n * n.factorial)`
with spacing `h = (b - a) / n`, hence a common nonzero factor
`(-1) ^ n / (h ^ n * n.factorial)` times `(-1) ^ j * n.choose j`. Off the nodes, any nonzero
multiple of the simplified weights gives the Lagrange interpolant in the second barycentric
formula, so the simplified weights do not depend on `a` and `b`. The ratio of the largest to
the smallest absolute raw weight is `n.choose (n / 2)`, i.e. `C(n, ⌊n / 2⌋)`; as `n → ∞` this
ratio is of order `2 ^ n / √n`.

Source: J.-P. Berrut and L. N. Trefethen, "Barycentric Lagrange interpolation", *SIAM Review*
46(3):501–517, 2004, Section 5, the formula `w_j = (-1) ^ (n - j) * C(n, j) / (h ^ n * n!)`
for spacing `h`, its simplification (5.1), and the discussion after it,
https://people.maths.ox.ac.uk/trefethen/barycentric.pdf. -/
public theorem_wanted equispaced_barycentric_weights {a b : ℝ} (hab : a < b) :
    let s (n : ℕ) := range (n + 1)
    let h (n : ℕ) := (b - a) / n
    let v (n j : ℕ) := a + j * h n
    let w (n : ℕ) := Lagrange.nodalWeight (s n) (v n)
    let u (n j : ℕ) := (-1 : ℝ) ^ j * n.choose j
    let ratio (n : ℕ) :=
      let hs : (s n).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos n)⟩
      (s n).sup' hs (fun j => |w n j|) / (s n).inf' hs (fun j => |w n j|)
    (∀ n : ℕ, 0 < n →
      (∀ j ≤ n, w n j = (-1 : ℝ) ^ (n - j) * n.choose j / (h n ^ n * n.factorial) ∧
        w n j = ((-1 : ℝ) ^ n / (h n ^ n * n.factorial)) * u n j) ∧
      (∀ (x : ℝ), (∀ j ∈ s n, x ≠ v n j) → ∀ (y : ℕ → ℝ) (c : ℝ), c ≠ 0 →
        (Lagrange.interpolate (s n) (v n) y).eval x =
          (∑ j ∈ s n, c * u n j * (x - v n j)⁻¹ * y j) /
            (∑ j ∈ s n, c * u n j * (x - v n j)⁻¹)) ∧
      ratio n = n.choose (n / 2)) ∧
    ratio =Θ[atTop] fun n : ℕ => (2 : ℝ) ^ n / Real.sqrt n

end WantedExt.Analysis.EquispacedBarycentricWeightsWanted
