# Holomorphic chart for a transverse hypersurface cut

**Lemma (local chart for the transverse-intersection step in Proposition 10.10).** Let $M$ be a smooth complex submanifold of $\mathbb C^d$ of dimension $m$ through $p$, and let $H$ be a smooth complex hypersurface through $p$. Suppose $T_pM+T_pH=T_p\mathbb C^d$. There is a holomorphic coordinate chart on $M$ centered at $p$ in which $M\cap H$ is the zero set of the first coordinate. In particular, $M\cap H$ is smooth of complex codimension one in $M$ near $p$, with tangent space $T_pM\cap T_pH$ at $p$.

## Proof

Choose a local holomorphic defining function $g$ for $H$ with $\mathrm dg_p\ne 0$. Its differential has kernel $T_pH$. Transversality implies that $T_pM$ is not contained in this kernel, so $\mathrm d(g|_M)_p\ne 0$. Choose holomorphic coordinates $(u_1,\ldots,u_m)$ on $M$ centered at $p$, ordering them so that the derivative of $g|_M$ in the $u_1$ direction is nonzero at $p$.

On a neighborhood $U$ of $p$ in $M$ where $g$ and all the coordinates $u_j$ are defined, set

$$
\Phi(q)=\bigl(g(q),u_2(q),\ldots,u_m(q)\bigr),\qquad q\in U.
$$

Since $p\in H$, we have $g(p)=0$, so $\Phi(p)=0$. The differential of $\Phi$ at $p$ is invertible: the last $m-1$ coordinates are unchanged, and the first coordinate has nonzero derivative in the $u_1$ direction. The holomorphic inverse function theorem makes $\Phi$ a chart after shrinking $U$. In this chart $M\cap H$ is the first coordinate hyperplane, so its tangent space at $p$ is the kernel of $\mathrm d(g|_M)_p$, namely $T_pM\cap T_pH$.

## Proof depends on

- [Inverse function theorem on manifolds](../../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-is-invertible-mfderiv.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §10.1, proof of Proposition 10.10, printed p. 314 (smoothness and tangent space of a transverse intersection); §10.2, equation (10.4), printed p. 316 (parallel coordinate construction for transverse divisors). [Public author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
