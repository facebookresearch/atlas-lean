# Supporting hyperplane from a real logarithmic gradient

Let $A,H$ be real polynomials in $n\ge 1$ variables, relatively prime when viewed over $\mathbb C$, with $H\ne 0$, and fix a Laurent expansion of $A/H$ with nonempty open [convergence domain](laurent-convergence-domain.md) $\ell^{-1}(U)$, where $\ell$ is the log-modulus map of [log-modulus fibres](log-modulus-fibre.md). Let $w\in(\mathbb C\setminus\{0\})^n$ be [minimal](minimal-point-of-a-laurent-expansion.md) for this expansion, and suppose that $(w_j\,\partial_j H(w))_{j=1}^n=\gamma v$ with $\gamma\in\mathbb C\setminus\{0\}$ and $v\in\mathbb R^n\setminus\{0\}$. Then the hyperplane $v\cdot(u-\ell(w))=0$ supports $\overline U$ at $\ell(w)$: either $v\cdot(u-\ell(w))\le 0$ for every $u\in U$, or $v\cdot(u-\ell(w))\ge 0$ for every $u\in U$.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)
- [Domain of absolute convergence of a Laurent series](laurent-convergence-domain.md)
- [Minimal points of a Laurent expansion](minimal-point-of-a-laurent-expansion.md)

## Proof depends on


- [Logarithmic convexity of Laurent convergence](log-convex-laurent-convergence.md)
- [Nonremovable singularities of a reduced rational function](singular-locus-of-reduced-rational-function.md)
- [Log-modulus tangent image at a smooth zero](log-modulus-tangent-image.md)

## Expansion

The [log-modulus tangent image](log-modulus-tangent-image.md) identifies the affine first-order image plane at $x=\ell(w)\in\partial U$. The remaining step is to show that, because $U$ is open and convex and avoids the log-modulus image of the local zero set of $H$ near $w$, this plane leaves $U$ in a single closed half-space. This boundary argument must not assume that the local image or $\partial U$ is a smooth hypersurface.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, supporting hyperplanes and inward and outward normals, printed p. 175, and the proof of Theorem 6.44(b), printed p. 177: "If the real vector $v$ is non-zero then it is the normal vector to the tangent plane of a neighborhood of $w$ in $\mathcal V$ under the Relog map, meaning it is the normal to a supporting hyperplane of the convex component $B$ of $\mathtt{amoeba}(Q)^c$ with $w$ on its boundary." <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
