# Periodic conservation for linear schemes with total weight one

This node tracks the conservation of the total for explicit linear schemes on a periodic grid. On the periodic grid $\mathbb{Z}/N\mathbb{Z}$ with $N \ge 1$, let $K \subset \mathbb{Z}$ be a finite set and let $(c_k)_{k \in K}$ be real coefficients of total weight $\sum_{k \in K} c_k = 1$, with no sign condition, and consider the scheme $q^{n+1}_j = \sum_{k \in K} c_k \, q^n_{j+k}$ with indices modulo $N$. The node covers the conservation of $\sum_{j} q^n_j$ from one step to the next for every such scheme.

## Expansion

A sound expansion has one planned page stating that $\sum_{j \in \mathbb{Z}/N\mathbb{Z}} q^{n+1}_j = \sum_{j \in \mathbb{Z}/N\mathbb{Z}} q^n_j$ for every finite stencil and every choice of coefficients of total weight one, credited to a source that states it for a general finite stencil, or stated in Lean and proved. The pages under Related topics treat special cases; none states conservation for arbitrary finite stencils of total weight one.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Maximum principle for linear schemes with nonnegative weights](linear-schemes-with-nonnegative-weights-summing-to-one.md): the same schemes with nonnegative coefficients, and their maximum principle.
- [Upwind step conserves mass](../upwind-advection-of-a-traveling-wave-and-its-nod/upwind-step-mass-eq.md): the periodic upwind step.
- [Periodic upwind–diffusion scheme](../upwind-scheme/finite-volume-schemes-for-transport/periodic-upwind-diffusion-scheme.md): a periodic three-point scheme with nonnegative coefficients.
- [Conservative three-point finite-volume scheme and discrete mass conservation](../conservative-finite-volume-schemes/conservative-three-point-finite-volume-scheme.md): three-point schemes in conservation form.

## Sources

- Mathlib at the pinned commit, `Finset.sum_comm` (`Mathlib/Algebra/BigOperators/Group/Finset/Sigma.lean`, the additive form of `Finset.prod_comm`: two finite sums can be exchanged) and `Equiv.sum_comp` (`Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean`, the additive form of `Equiv.prod_comp`: a sum over a finite type is unchanged by a bijection, here the shift $j \mapsto j + k$ of $\mathbb{Z}/N\mathbb{Z}$). These are the two steps of a proof; neither states the conservation identity. <https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset>
