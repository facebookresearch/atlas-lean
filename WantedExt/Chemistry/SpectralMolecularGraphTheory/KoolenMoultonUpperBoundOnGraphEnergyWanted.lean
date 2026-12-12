/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-! # Koolen–Moulton upper bound on graph energy -/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Koolen–Moulton bound.** Let `G` be a finite simple graph with `n` vertices, `m` edges,
average degree `d = 2 m / n` and energy `E(G) = ∑ |λ_i|`. If `2 m ≥ n`, then the radicand
`(n - 1)(2 m - d²)` is nonnegative and `E(G) ≤ d + √((n - 1)(2 m - d²))`. Equality holds iff
`G ≅ (n/2) K₂` (every vertex has degree `1`), or `G ≅ K_n` (`G = ⊤`), or `G` is a connected
non-complete strongly regular graph of degree `d` whose eigenvalues other than the (simple) degree
eigenvalue all have absolute value `√((2 m - d²)/(n - 1))`.

Source: Jack H. Koolen and Vincent Moulton, *Maximal Energy Graphs*, Adv. in Appl. Math. 26(1)
(2001) 47–52, https://doi.org/10.1006/aama.2000.0705. -/
public theorem_wanted koolenMoulton_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card V ≤ 2 * G.edgeFinset.card →
      let n : ℝ := Fintype.card V
      let m : ℝ := G.edgeFinset.card
      let d : ℝ := 2 * m / n
      0 ≤ (n - 1) * (2 * m - d ^ 2) ∧
        graphEnergy G ≤ d + Real.sqrt ((n - 1) * (2 * m - d ^ 2)) ∧
        (graphEnergy G = d + Real.sqrt ((n - 1) * (2 * m - d ^ 2)) ↔
          G.IsRegularOfDegree 1 ∨ G = ⊤ ∨
            (G.Connected ∧ G ≠ ⊤ ∧
              (∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ ∧ (k : ℝ) = d) ∧
              ∀ v : V, adjEigenvalues G v ≠ d →
                |adjEigenvalues G v| = Real.sqrt ((2 * m - d ^ 2) / (n - 1))))

/-- **Koolen–Moulton absolute bound.** Every graph on `n ≥ 1` vertices satisfies
`E(G) ≤ (n / 2)(1 + √n)`, with equality iff `G ≅ K₄` (`n = 4`, `G = ⊤`) or `G` is a non-complete
strongly regular graph with parameters `(n, (n + √n)/2, (n + 2√n)/4, (n + 2√n)/4)`. Such a
non-complete strongly regular graph requires `n = s²` with `s` even and `s ≥ 4`, so `n ≥ 16`.

Source: Jack H. Koolen and Vincent Moulton, *Maximal Energy Graphs*, Adv. in Appl. Math. 26(1)
(2001) 47–52, https://doi.org/10.1006/aama.2000.0705. -/
public theorem_wanted koolenMoulton_absolute_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < Fintype.card V →
    let n : ℝ := Fintype.card V
    graphEnergy G ≤ n / 2 * (1 + Real.sqrt n) ∧
      (graphEnergy G = n / 2 * (1 + Real.sqrt n) ↔
        (Fintype.card V = 4 ∧ G = ⊤) ∨
          (G ≠ ⊤ ∧ ∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ ∧
            (k : ℝ) = (n + Real.sqrt n) / 2 ∧ (ℓ : ℝ) = (n + 2 * Real.sqrt n) / 4 ∧
            (μ : ℝ) = (n + 2 * Real.sqrt n) / 4)) ∧
      ((G ≠ ⊤ ∧ ∃ k ℓ μ : ℕ, G.IsSRGWith (Fintype.card V) k ℓ μ ∧
          (k : ℝ) = (n + Real.sqrt n) / 2 ∧ (ℓ : ℝ) = (n + 2 * Real.sqrt n) / 4 ∧
          (μ : ℝ) = (n + 2 * Real.sqrt n) / 4) →
        ∃ s : ℕ, Fintype.card V = s ^ 2 ∧ Even s ∧ 4 ≤ s)

end WantedExt.Chemistry.SpectralMolecularGraphTheory
