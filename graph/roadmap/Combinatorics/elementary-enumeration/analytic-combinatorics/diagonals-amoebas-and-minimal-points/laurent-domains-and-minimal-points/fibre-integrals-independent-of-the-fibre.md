# Cauchy integrals over log-modulus fibres do not depend on the fibre

Let $U\subseteq\mathbb R^n$ be nonempty, open and [convex](../../../../../Geometry/convex-geometry/convex-set.md), with $n\ge 1$, and let $g$ be holomorphic on $\ell^{-1}(U)$, where $\ell$ is the log-modulus map of [log-modulus fibres](log-modulus-fibre.md). For every $m\in\mathbb Z^n$ the integral

$$\frac{1}{(2\pi i)^n}\int_{T_x}g(z)\prod_{j=1}^n z_j^{-m_j-1}\,dz_1\cdots dz_n$$

over the fibre $T_x$, the iterated circle integral with every coordinate circle traversed once counterclockwise, takes the same value for every $x\in U$.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

None.

## Proof outline

Changing one coordinate $x_j$ along a segment in $U$ changes only the $j$th circle of the fibre, and the one-variable Cauchy theorem for two concentric circles of an annulus on which the integrand is holomorphic in $z_j$ leaves the integral unchanged. Any two points of the open connected set $U$ are joined by finitely many such steps.

## Expansion

A good expansion adds a page for the one-variable Cauchy theorem that the integrals of a function holomorphic on an annulus over two concentric circles in it are equal, and links it under `## Proof depends on`.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.1, Theorem 6.4(3), equation (6.1) "for any $x\in B$", printed pp. 152–153, and the proof of Theorem 6.4, printed p. 156: "By analyticity, the integral (6.1) defining $a_r$ is independent of the value of $x\in B$ defining the chain of integration $T_e(x)$." <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
