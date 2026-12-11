# Sobolev capacity of increasing unions

Fix $1<p<\infty$. If $E_1\subseteq E_2\subseteq\cdots$ are arbitrary subsets of $\mathbb R^n$, their inhomogeneous Sobolev capacities satisfy

$$
\operatorname{cap}_p\!\left(\bigcup_{j=1}^{\infty}E_j\right)
=\lim_{j\to\infty}\operatorname{cap}_p(E_j).
$$

The limit is in $[0,\infty]$; the sets need not be open, compact or measurable.

## Depends on

- [Inhomogeneous Sobolev capacity](inhomogeneous-sobolev-capacity.md): the variational capacity uses the full first-order energy on Euclidean space.

## Proof depends on

- [Sobolev capacity is an outer measure](sobolev-capacity-is-an-outer-measure.md): monotonicity gives the bound of the limiting capacities by the capacity of the union.
- [Bounded test functions for Sobolev capacity](bounded-test-functions-for-sobolev-capacity.md): take normalized near-minimizers and their running maxima; the maxima are admissible on the successive sets.
- [Weak lower semicontinuity of the norm](../../../banach-spaces/duality-and-weak-topologies/weak-topology-and-weak-convergence/norm-le-liminf-norm-of-forall-tendsto.md): pass the bound on the energies of these maxima to their weak Sobolev limit.

## Expansion

Attach the min–max energy identity, its telescoping near-minimizer bound and the weak limit identification in §4.1, Theorem 4.6 (pp. 95–97).

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.1, “Sobolev capacity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=98), Department of Mathematics, Aalto University, 2026, Theorem 4.6 and proof, printed pp. 95–97; see §2.3, Lemma 2.11 and Theorem 2.24.

## Related topics

- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): the corresponding continuity property of a measure is not a substitute for the capacity argument.
