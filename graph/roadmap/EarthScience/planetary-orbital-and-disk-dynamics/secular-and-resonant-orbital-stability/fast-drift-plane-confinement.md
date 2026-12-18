# How far a resonance can extend along a fast drift plane

Use the steep analytic data with $w\le\|\omega\|\le W$, Lipschitz constant $M$, steepness radius $r$, coefficients $C_j$ and indices $\alpha_j$. In an action ball $B\subset U$ of radius at most $r/2$, let $L$ be the span of a maximal $K$-lattice of rank $1\le j<n$. At width $\delta>0$ the corresponding zone is $Z(\delta)=\{I\in B:\|\Pi_L\omega(I)\|<\delta\}$.

Choose a margin $\rho>0$ and require

$$
0<\delta\le w\min\{\rho/r,1/\sqrt{2}\}.
$$

For any $I\in Z(\delta)\cap B^{-\rho}$, take the connected component containing $I$ of

$$
(I+L)\cap Z(\delta)\cap B^{-\rho},
\qquad B^{-\rho}=\{J\in B:B(J,\rho)\subset B\}.
$$

Every $I'$ in this component satisfies

$$
\|I'-I\|<4\left(\frac{2W+Mr}{w}\frac{\delta}{C_j}\right)^{1/\alpha_j}.
$$

This bounds travel within a single connected piece of the zone in the plane. It is not an assertion that trajectories must depart from the plane.

## Depends on

- [Steepness of an integrable Hamiltonian](steepness-of-an-integrable-hamiltonian.md)
- [Analytic action–angle data](analytic-action-angle-data.md)
- [Resonance lattices and zones](resonant-block-cover.md)

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md) for the projected radius along a connecting path.
- [Orthogonal complement](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md) of the initial frequency line.

## Sources

- M. Guzzo, L. Chierchia and G. Benettin, [*The Steep Nekhoroshev’s Theorem*](https://arxiv.org/pdf/1403.6776v1#page=10), (35), §2.3, proof of Lemma 2.1, Step 1, pp. 10–13, (46)–(48) and (55)–(57). [Communications in Mathematical Physics 342 (2016)](https://doi.org/10.1007/s00220-015-2555-x).
