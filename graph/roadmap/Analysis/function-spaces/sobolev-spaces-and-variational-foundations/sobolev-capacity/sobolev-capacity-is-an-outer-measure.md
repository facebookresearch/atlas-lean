# Sobolev capacity is an outer measure

For $1<p<\infty$, the inhomogeneous Sobolev $p$-capacity is an outer measure on $\mathbb R^n$. It assigns zero to $\varnothing$, satisfies $\operatorname{cap}_p(E)\le\operatorname{cap}_p(F)$ whenever $E\subseteq F$, and obeys

$$
\operatorname{cap}_p\!\left(\bigcup_{j=1}^{\infty}E_j\right)
\le\sum_{j=1}^{\infty}\operatorname{cap}_p(E_j)
$$

for every sequence of subsets of $\mathbb R^n$. Neither disjointness nor measurability is assumed.

## Depends on

- [Inhomogeneous Sobolev capacity](inhomogeneous-sobolev-capacity.md): the variational capacity uses the full first-order energy on Euclidean space.

## Proof depends on

- [Bounded test functions for Sobolev capacity](bounded-test-functions-for-sobolev-capacity.md): choose near-minimizing admissible functions between zero and one before forming their finite maxima.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): integrals of the nonnegative sums of the individual energy densities increase to the sum of the energies.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): one may discard the countable union of the exceptional null sets on the admissibility neighbourhoods.
- [Weak lower semicontinuity of the norm](../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md): for bounded finite maxima, passage to their weak Sobolev limit preserves the upper energy bound.

## Expansion

Attach the finite-maximum gradient rule and weak Sobolev limit identification used in §4.1, Theorem 4.4 (pp. 94–95; Remarks 2.4 and Theorem 2.24).

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.1, “Sobolev capacity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97), Department of Mathematics, Aalto University, 2026, Theorem 4.4 and proof, printed pp. 94–95.
