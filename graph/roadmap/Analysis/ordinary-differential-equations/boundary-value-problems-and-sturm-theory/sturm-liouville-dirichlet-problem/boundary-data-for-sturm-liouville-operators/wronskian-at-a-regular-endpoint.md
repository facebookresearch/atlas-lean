# Wronskian at a regular Sturm–Liouville endpoint

Let $e$ be a regular endpoint of $I=(a,b)$ for a Sturm–Liouville expression $\tau$ with coefficients $p,q,r$. For $v,f$ in the maximal domain $D(\tau)$, write $h(e)$ and $h^{[1]}(e)$ for the traces of $h$ and $h^{[1]}=ph'$ at $e$, for $h=v,f$. The endpoint Wronskian is the determinant of these two pairs of traces:

$$
W_e(v,f)=\lim_{\substack{x\to e\\x\in I}} W_x(v,f)
=v(e)f^{[1]}(e)-v^{[1]}(e)f(e).
$$

The formula is bilinear, with no conjugation of $v$.

## Depends on

- [Sturm–Liouville expression with locally integrable coefficients](sturm-liouville-expression-with-locally-integrable-coefficients.md)
- [Regularity of a Sturm–Liouville endpoint](regularity-at-one-endpoint.md)
- [Maximal domain of the Sturm–Liouville expression](maximal-domain-in-the-weighted-square-integrable-space.md)
- [Continuous traces at a regular Sturm–Liouville endpoint](continuous-traces-at-a-regular-endpoint.md)
- [Endpoint Wronskians on the maximal domain](endpoint-wronskians-on-the-maximal-domain.md)
- [Modified Wronskian in quasi-derivatives](modified-wronskian-in-quasi-derivatives.md)

## Proof depends on

- [A map into a product space is continuous iff each coordinate function is continuous](../../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md): the four extended coordinates on $I\cup\{e\}$.
- [The composite of two continuous maps is continuous](../../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-maps-composite-continuous.md): composition with the determinant $(s,t,u,w)\mapsto sw-tu$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=235), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §9.1, (9.5) and the endpoint convention following (9.7), p. 218, and the remark after Theorem 9.1, p. 219; §9.2, (9.18), p. 223, written there at the left endpoint.
- Pinned Mathlib, limits of [products](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Monoid/Defs.lean#L77-L80) and [differences](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Group/Defs.lean#L140-L143) for the two-by-two determinant, and [uniqueness of a limit in a Hausdorff space](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Separation/Hausdorff.lean#L179-L181).
