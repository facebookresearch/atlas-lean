# Normal torus integral at transverse poles

Use the mixed chart $z=Z(t,y)=\Psi^{-1}(t,y)$ at $p\in(\mathbb C^*)^d$, with $k$ ordered normal coordinates $t$ and $d-k$ tangential coordinates $y$. Let $m_1,\dots,m_k$ be positive integers, let $A$ be holomorphic on a neighbourhood of the chart product in use, and let $\gamma$ be an oriented piecewise smooth real $(d-k)$-chain in the tangential chart. Work in a chart polydisc containing the product of the normal discs and the support of $\gamma$. Write $dz=dz_1\wedge\cdots\wedge dz_d$, $dy$ for the ordered tangential volume form, and $T_\epsilon$ for the ordered product of the $k$ positive circles $|t_j|=\epsilon$.

For the normal-first lift of $T_\epsilon\times\gamma$ one has

$$\frac{1}{(2\pi i)^k}\int_{Z(T_\epsilon\times\gamma)}\frac{A(z)}{\prod_{j=1}^kQ_j(z)^{m_j}}\,dz =\int_\gamma [t_1^{m_1-1}\cdots t_k^{m_k-1}]\bigl(A(Z(t,y))\det J_Z(t,y)\bigr)\,dy.$$

Here the bracket takes the Taylor coefficient at $t=0$ with $y$ fixed. For $k=d$, take $\gamma$ to be a positively oriented point, so the right side is scalar evaluation. The identity concerns the specified local product contour; it does not compare it with a coefficient contour.



## Related topics

- [Simple hypersurface residue form](../smooth-point-asymptotics/simple-hypersurface-residue-form.md)

## Depends on

- [Mixed coordinates for transverse divisors](mixed-coordinates-for-transverse-divisors.md)
- [Holomorphic Forms](../../../../../AlgebraicGeometry/not-yet-classified/holomorphic-de-rham/holomorphic-forms.md)

## Proof depends on

- [Taylor's theorem with Cauchy integral remainder](../../../../../Analysis/complex-analysis/cauchy-theory/complex-integration-and-cauchy-s-theorem/contour-integrals-and-antiderivatives/exists-taylor-remainder-circle-integral.md)
- [Product integral as an iterated integral](../../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, Appendix C, Theorem C.17(iii) and its successive circle argument, printed pp. 511–512; Theorem C.24, normal-coordinate reduction (C.2.18)–(C.2.20), printed pp. 517–518; §10.2, proof of Theorem 10.15 up to the saddle step, printed p. 318. [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=517).
