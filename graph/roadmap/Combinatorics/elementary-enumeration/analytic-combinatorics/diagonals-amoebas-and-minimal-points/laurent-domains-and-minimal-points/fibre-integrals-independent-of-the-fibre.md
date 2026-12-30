# Cauchy integrals over log-modulus fibres do not depend on the fibre

Let $U\subseteq\mathbb R^n$ be nonempty, open and [convex](../../../../../Geometry/convex-geometry/convex-set.md), with $n\ge 1$, and let $g$ be holomorphic on $\ell^{-1}(U)$, where $\ell$ is the log-modulus map of [log-modulus fibres](log-modulus-fibre.md). For every $m\in\mathbb Z^n$ the integral

$$\frac{1}{(2\pi i)^n}\int_{T_x}g(z)\prod_{j=1}^n z_j^{-m_j-1}\,dz_1\cdots dz_n$$

over the fibre $T_x$, the iterated circle integral with every coordinate circle traversed once counterclockwise, takes the same value for every $x\in U$.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [Cauchy–Goursat on an annulus with continuous boundary values](annular-cauchy-goursat-with-boundary-continuity.md)
- [Taking one coordinate outside a torus integral](one-coordinate-of-a-torus-integral.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.1, Theorem 6.4(3), equation (6.1) "for any $x\in B$", printed pp. 152–153, and the proof of Theorem 6.4, printed p. 156: "By analyticity, the integral (6.1) defining $a_r$ is independent of the value of $x\in B$ defining the chain of integration $T_e(x)$." <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
