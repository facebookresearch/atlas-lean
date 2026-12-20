# Tangent spaces at a smooth minimal point

Let $A,H$ be real polynomials in $n\ge 1$ variables, relatively prime when viewed over $\mathbb C$, with $H\ne 0$, and fix a Laurent expansion of $A/H$ with nonempty open [convergence domain](laurent-convergence-domain.md) $\ell^{-1}(U)$, where $\ell$ is the log-modulus map of [log-modulus fibres](log-modulus-fibre.md). Let $w\in(\mathbb C\setminus\{0\})^n$ be [minimal](minimal-point-of-a-laurent-expansion.md) for this expansion, with $H(w)=0$ and $\nabla H(w)\ne 0$. Let $K\subseteq\mathbb C^n$ be the [tangent space](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/tangent-spaces-of-algebraic-sets/tangent-space-poly.md) at $w$ of the hypersurface $H=0$, with $H$ viewed as a polynomial over $\mathbb C$: the complex subspace of vectors $\xi$ with $\sum_{j=1}^n\partial_jH(w)\,\xi_j=0$. Let $L=\{(it_1w_1,\dots,it_nw_n):t\in\mathbb R^n\}$. Then $K$ and $L$, viewed as real subspaces of $\mathbb C^n\cong\mathbb R^{2n}$, do not together span $\mathbb C^n$.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)
- [Domain of absolute convergence of a Laurent series](laurent-convergence-domain.md)
- [Minimal points of a Laurent expansion](minimal-point-of-a-laurent-expansion.md)
- [Tangent space of a hypersurface](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/tangent-spaces-of-algebraic-sets/tangent-space-poly.md)

## Proof depends on

- [Regular level sets are locally parametrized by immersions](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-parametrization.md)

## Expansion

- A good expansion has, from a source that settles it, a page stating that if $K$ and $L$ together span $\mathbb C^n$, then $\ell$ maps every neighbourhood of $w$ in $\{H=0\}$ onto a neighbourhood of $\ell(w)$, and links it with [Nonremovable singularities of a reduced rational function](singular-locus-of-reduced-rational-function.md) under `## Proof depends on`.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, proof of Theorem 6.44(b), printed p. 176: "If $w$ is a minimal point then the tangent spaces to $\mathcal V$ and $T(w)$ at $w$ can't jointly span all of $\mathbb C^d$ as a $2d$-dimensional real vector space." <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
