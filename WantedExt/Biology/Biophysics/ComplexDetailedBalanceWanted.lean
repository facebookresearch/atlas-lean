/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Complex balancing and detailed balancing under formal balancing

A reversible mass-action system is a finite digraph on vertices `V` without loops, whose vertex
`i` is labelled by a complex `y_i ∈ ℕ^S` (distinct vertices may carry the same complex), with a
rate constant `κ_{ij} > 0` on each edge `i → j`, and such that `j → i` is an edge whenever
`i → j` is. Rate constants are encoded as a matrix `κ` with `κ_{ii} = 0`, `κ_{ij} ≥ 0`, and
`κ_{ij} > 0` exactly on the edges. The system `dc/dt = Ψ(c) A_κ Y`, with
`Ψ(c) = (c^{y_1}, …, c^{y_n})`, is

* **complex balanced** if `Ψ(c) A_κ = 0` for some positive `c`, that is, at every vertex `i` the
  inflow `∑_j κ_{ji} c^{y_j}` equals the outflow `∑_j κ_{ij} c^{y_i}`;
* **detailed balanced** if for some positive `c`, `κ_{ij} c^{y_i} = κ_{ji} c^{y_j}` for every
  edge `i → j`;
* **formally balanced** if for every cycle of the underlying undirected simple graph, the product
  of the rate constants along one orientation equals the product along the other.

**Theorem 1.1** (Dickenstein–Pérez Millán 2011). For a reversible mass-action system, the rate
constants are formally balanced and the system is complex balanced if and only if the system is
detailed balanced.

Complex balance is stated per vertex, as in the source, so vertices with equal complexes are not
aggregated. A cycle of the undirected graph is a sequence of `m ≥ 3` distinct vertices with
consecutive vertices (cyclically) adjacent. The source proves the implication from detailed
balance to formal balance by citing Feinberg (1989). Complex balance of mass-action networks with
natural-number complexes is developed in `Domains.Biology.Dynamics.ComplexBalanced`, and
Kolmogorov's cycle criterion for Markov chains in
`MathlibExt.Probability.KolmogorovCycleSufficiency` and
`MathlibExt.Probability.KolmogorovCycleNecessity`; neither states this theorem.

Sources: A. Dickenstein, M. Pérez Millán, "How far is complex balancing from detailed
balancing?", Bull. Math. Biol. 73 (2011) 811–828, Section 1, Theorem 1.1 (arXiv:1001.0947);
M. Feinberg, "Necessary and sufficient conditions for detailed balancing in mass action
systems of arbitrary complexity", Chem. Eng. Sci. 44 (1989) 1819–1827.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Domains.Biology.Dynamics.ComplexDetailedBalance

@[expose] public section

namespace WantedExt.Biology.Biophysics.ComplexDetailedBalanceWanted

variable {V S : Type*} [Fintype V] [Fintype S]

end WantedExt.Biology.Biophysics.ComplexDetailedBalanceWanted
