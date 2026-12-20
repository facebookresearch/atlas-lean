# Feigenbaum's renormalization fixed point and its hyperbolicity

Give the space $\mathcal{QG}$ of quadratic-like germs up to rescaling Lyubich’s topology and complex analytic structure. Write $P_c(z)=z^2+c$ and let $M_0$ be the Mandelbrot set. Take a real little Mandelbrot copy $M\ne M_0$ with center $c_0\in\mathbb R$. Its period $p$ is the least positive period of $0$ under $P_{c_0}$.

For a germ with connected Julia set, let $\chi(f)$ be its straightening parameter: $P_{\chi(f)}$ belongs to the hybrid class $\mathcal H(f)$. The full strip is $\mathcal T_M=\chi^{-1}(M)$. To specify the operator domain, set $\widehat M=M$ for a primitive copy and $\widehat M=M\setminus\{r_M\}$ for a satellite copy, where the root $r_M$ corresponds to $1/4$ under the canonical homeomorphism from $M$ to $M_0$.

The domain of the stationary renormalization $\mathcal R_M$ is the straightening preimage $\mathcal T_{\widehat M}=\chi^{-1}(\widehat M)$. Thus for a satellite copy the domain is $\chi^{-1}(M\setminus\{r_M\})$, not the full strip. The operator takes the quadratic-like restriction of the $p$th iterate prescribed by $M$, up to rescaling.

The target is Lyubich’s fixed-point and hyperbolicity theorem for real Mandelbrot copies (§6.4, Theorem 6.6):

1. There is exactly one fixed germ $f_*$ of $\mathcal R_M$. It is real, meaning that it preserves the real line.
2. The operator is hyperbolic at $f_*$.
3. The stable manifold $W^s(f_*)$ equals $\mathcal H(f_*)$ and has complex codimension one. Forward renormalizations on this manifold converge exponentially to $f_*$ (Theorem 6.1).
4. The local unstable manifold at $f_*$ has complex dimension one (Theorem 6.4), and the unstable eigenvalue $\lambda_*$ is positive.

The real copy of period two gives period-doubling renormalization.

## Depends on

- [Quadratic-like maps of plane disks](../logistic-map-bifurcation/feigenbaum-renormalization/quadratic-like-maps.md)
- [Quadratic-like germs up to rescaling](../logistic-map-bifurcation/feigenbaum-renormalization/quadratic-like-germs.md)
- [The Mandelbrot set](../../complex-dynamics/mandelbrot-set/mandelbrot.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- The topology and analytic structure on $\mathcal{QG}$, hybrid equivalence, straightening and the connectedness locus.
- Little Mandelbrot copies, their roots and periods, renormalization strips and the stationary operator.
- Hyperbolicity on the space of germs and the stable and local unstable manifolds.

## Proof depends on

- Real a priori bounds for bounded combinatorics, including the finite-tower bounds away from the cusp (Theorem 5.6 and Corollary 5.7).
- The fixed point and stable manifold under a priori bounds (Theorem 6.1), the invariant splitting (Theorem 6.3) and the local unstable manifold (Theorem 6.4).
- The orientation argument for the real unstable direction (§6.4).

## Expansion

Specify hybrid equivalence and the analytic structure on the quotient before treating the renormalization operator. Separate the conditional stable-manifold and splitting results from the real bounds that yield the unconditional fixed point. Treat continuation of the local unstable manifold and possible transverse intersections separately. Before stating such a result, specify which modulus is being bounded and check its quantifiers.

## Related results

- [Feigenbaum renormalization](../logistic-map-bifurcation/feigenbaum-renormalization/README.md)
- [Period-doubling (flip) bifurcation for scalar maps](period-doubling-flip-bifurcation.md)
- [Local stable and unstable sets at a hyperbolic fixed point](../stable-manifold-theorem/stable-unstable-manifolds-exist.md)

## Sources

- Mikhail Lyubich, [*Feigenbaum-Coullet-Tresser universality and Milnor’s Hairiness Conjecture*](https://arxiv.org/pdf/math/9903201v1), *Annals of Mathematics* (2) **149** (1999), no. 2, 319–420, §1.2, p. 321, for the full strip; §3.1, pp. 332–334, for germs up to rescaling; §§3.4–3.5, pp. 339–341, for hybrid classes; §4.1, p. 342, for the analytic structure; §§5.1–5.3, pp. 362–364, for copies and renormalization, specifically §5.2, (5.2) and the following note, for the satellite domain; §5.6, p. 367; Theorem 6.1, p. 371, for the stable manifold and exponential convergence; Theorem 6.3, p. 373, for the splitting; Theorem 6.4 for the local unstable manifold; §6.4, Theorem 6.6, p. 377, for the real case. The [arXiv:math/9903201v1 record](https://arxiv.org/abs/math/9903201v1) identifies this as the published version (checked 20 December 2026).
- Welington de Melo and Sebastian van Strien, [*One-Dimensional Dynamics*](https://doi.org/10.1007/978-3-642-78043-1), Springer, 1993, Chapter VI (not read; unverified).
