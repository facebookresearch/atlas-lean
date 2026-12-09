# Baker's specialization lemma for linear systems on curves

The specialization map $\tau_* : \operatorname{Div}(X) \to \operatorname{Div}(\Gamma)$ from a smooth projective curve $X/K$ to a semistable skeleton $\Gamma$ preserves degree and principal divisors and satisfies $r_\Gamma(\tau_*(D)) \ge r_X(D)$.

Let $(K, |\cdot|)$ be a complete algebraically closed nontrivially valued non-Archimedean field, let $X$ be a smooth proper connected curve over $K$, and let $\Gamma = \Sigma(X, \mathcal{X})$ be the metric dual graph (skeleton) of a semistable model $\mathcal{X}$ of $X$ over $K^\circ$ with Berkovich retraction $\tau : X(K) \to \Gamma$. Extending $\tau$ linearly defines the **specialization homomorphism** $\tau_* : \operatorname{Div}(X) \to \operatorname{Div}(\Gamma)$ on divisors.

1. (**Compatibility with linear equivalence.**) For every $f \in K(X)^\times$, $\tau_*(\operatorname{div}_X(f)) = \operatorname{div}_\Gamma(-\log|f||_\Gamma)$ is a principal divisor on the metric graph $\Gamma$ (using Baker's Laplacian convention $\operatorname{div}_\Gamma(F)(x) = -\sum_{v \in T_x \Gamma} d_v F(x)$, equivalently $+\sum_{v \in T_x \Gamma} d_v(\log|f|)(x)$). Hence $\tau_*$ descends to a degree-preserving group homomorphism $\operatorname{Pic}(X) \to \operatorname{Pic}(\Gamma)$.
2. (**Specialization inequality for ranks.**) For every divisor $D \in \operatorname{Div}(X)$, the Baker–Norine rank $r_\Gamma(\tau_*(D))$ on $\Gamma$ satisfies

$$r_\Gamma(\tau_*(D)) \ge r_X(D) = \dim_K H^0(X, \mathcal{O}_X(D)) - 1,$$

providing a tropical lower bound for algebraic Brill–Noether theory.

## Depends on

- [Vertex-weighted metric graph (abstract Baker–Payne–Rabinoff skeleton)](metric-graph-and-vertex-weighted-skeleton.md)
- [Berkovich skeleton and strong deformation retraction for semistable curves](berkovich-skeleton-and-retraction-for-curves.md)
- [Non-Archimedean Poincaré–Lelong slope formula on curve skeletons](baker-payne-rabinoff-slope-formula.md)

## Proof depends on

- [Non-Archimedean Poincaré–Lelong slope formula on curve skeletons](baker-payne-rabinoff-slope-formula.md)

## Sources

- Matthew Baker, *Specialization of linear systems from curves to graphs*, Algebra & Number Theory 2 (2008), no. 6, 613–653 ([doi:10.2140/ant.2008.2.613](https://doi.org/10.2140/ant.2008.2.613)), Lemma 2.1, Theorem 2.4, and Corollary 2.11, pp. 623–629.
- Matthew Baker, Sam Payne, and Joseph Rabinoff, *Nonarchimedean geometry, tropicalization, and metrics on curves*, Algebraic Geometry 3 (2016), no. 1, 63–105 ([doi:10.14231/AG-2016-004](https://doi.org/10.14231/AG-2016-004)), Section 5.15 and Remark 5.16, p. 95.
