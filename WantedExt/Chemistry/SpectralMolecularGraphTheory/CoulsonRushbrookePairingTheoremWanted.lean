/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-! # Coulson–Rushbrooke pairing theorem for alternant hydrocarbons -/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

open Matrix

/-- **Coulson–Rushbrooke pairing, part (a): eigenvector pairing.** Let `G` be a finite simple
graph with a bipartition `V = V₊ ⊔ V₋` (`V₊ = S`; either part may be empty, `G` need not be
connected), adjacency matrix `A`, and `D = diagonal ε` with `ε_r = 1` on `V₊`, `ε_r = -1` on `V₋`.

* If `A x = λ x` then `A (D x) = -λ (D x)`.
* `λ` and `-λ` have equal multiplicities in the adjacency spectrum.
* For the Hückel matrix `H = α I + β A`
  (`(α • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ)`), if `H c = E c` then
  `H (D c) = (2 α - E) (D c)`: the level `α + λ β` is paired with `α - λ β`, symmetrically about
  `α`, and the paired orbital has coefficients `c'_r = ε_r c_r`, so `|c'_r| = |c_r|` (in
  particular `D` preserves normalization).

The pairing holds for every real `α` and `β`; the chemical convention is `β < 0`. The statement
also holds for the empty graph (`n = 0`), so the hypothesis `n ≥ 1` of the source is not needed.

Sources: C. A. Coulson and G. S. Rushbrooke, *Note on the method of molecular orbitals*, Math.
Proc. Cambridge Philos. Soc. 36(2) (1940) 193–200, https://doi.org/10.1017/s0305004100017163;
Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986,
https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted coulsonRushbrooke_pairing {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) :
    G.IsBipartiteWith S Sᶜ →
      (∀ (x : V → ℝ) (lam : ℝ), G.adjMatrix ℝ *ᵥ x = lam • x →
        G.adjMatrix ℝ *ᵥ (Matrix.diagonal (partSign S) *ᵥ x) =
          (-lam) • (Matrix.diagonal (partSign S) *ᵥ x)) ∧
      (∀ lam : ℝ, (Finset.univ.filter fun v => adjEigenvalues G v = lam).card =
        (Finset.univ.filter fun v => adjEigenvalues G v = -lam).card) ∧
      (∀ (α β E : ℝ) (c : V → ℝ),
        (α • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ) *ᵥ c = E • c →
          (α • (1 : Matrix V V ℝ) + β • G.adjMatrix ℝ) *ᵥ
              (Matrix.diagonal (partSign S) *ᵥ c) =
            (2 * α - E) • (Matrix.diagonal (partSign S) *ᵥ c) ∧
          ∀ r : V, |(Matrix.diagonal (partSign S) *ᵥ c) r| = |c r|)

/-- **Coulson–Rushbrooke pairing, part (b): uniform charge density.** Let `G` be bipartite with
parts `S`, `Sᶜ` and adjacency matrix `A`, Hückel matrix `α I + β A` with `β < 0`. Take any
orthonormal eigendecomposition `A = U diag(μ) Uᵀ` (the columns of `U` are normalized orbitals;
the basis inside each degenerate level is arbitrary). In the neutral molecule with `n`
π-electrons, every bonding orbital (`μ i > 0`) doubly occupied, every antibonding orbital
(`μ i < 0`) empty and one electron in each orbital of the chosen orthonormal basis of the
nonbonding space (`μ i = 0`):

* the occupation numbers add up to `n`, i.e. `n - 2 rank P₊ = rank P₀`;
* the charge density `q_r = 2 (P₊)_rr + (P₀)_rr = ∑ᵢ nᵢ (U r i)²` equals `1` for every atom `r`.

Because the statement holds for every orthonormal eigendecomposition, `q_r` is independent of the
bases chosen within degenerate levels. The occupation encodes `β < 0` through the sign of the
adjacency eigenvalue (bonding means `λ > 0`).

Sources: Coulson and Rushbrooke, Math. Proc. Cambridge Philos. Soc. 36(2) (1940) 193–200,
https://doi.org/10.1017/s0305004100017163; Gutman and Polansky, *Mathematical Concepts in Organic
Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted coulsonRushbrooke_uniformCharge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (U : Matrix V V ℝ) (μ : V → ℝ) :
    G.IsBipartiteWith S Sᶜ → IsOrthonormalEigendecomposition (G.adjMatrix ℝ) U μ →
      (∑ i, huckelOccupation (μ i) = (Fintype.card V : ℝ)) ∧
      ∀ r : V, chargeBondOrderMatrix U μ r r = 1

/-- **Coulson–Rushbrooke pairing, part (c): converse.** A finite simple graph whose adjacency
spectrum is symmetric about `0`, with multiplicities (`λ` and `-λ` occur equally often for every
real `λ`), is bipartite: some set `S` and its complement form a bipartition.

Sources: Coulson and Rushbrooke, Math. Proc. Cambridge Philos. Soc. 36(2) (1940) 193–200,
https://doi.org/10.1017/s0305004100017163; Gutman and Polansky, *Mathematical Concepts in Organic
Chemistry*, Springer, 1986, https://doi.org/10.1007/978-3-642-70982-1. -/
public theorem_wanted coulsonRushbrooke_converse {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ lam : ℝ, (Finset.univ.filter fun v => adjEigenvalues G v = lam).card =
      (Finset.univ.filter fun v => adjEigenvalues G v = -lam).card) →
      ∃ S : Set V, G.IsBipartiteWith S Sᶜ

end WantedExt.Chemistry.SpectralMolecularGraphTheory
