# Logarithmic gradient at a minimal point

Let $A,H$ be real polynomials in $n\ge 1$ variables, relatively prime when viewed over $\mathbb C$, with $H\ne 0$, and fix a Laurent expansion of $A/H$ with nonempty open [convergence domain](laurent-convergence-domain.md) $\ell^{-1}(U)$, where $\ell$ is the log-modulus map of [log-modulus fibres](log-modulus-fibre.md). Let $w\in(\mathbb C\setminus\{0\})^n$ be [minimal](minimal-point-of-a-laurent-expansion.md) for this expansion. The vector

$$G=(w_j\,\partial_j H(w))_{j=1}^n$$

can be written as $G=\gamma v$ with $\gamma\in\mathbb C\setminus\{0\}$ and $v\in\mathbb R^n$. If $G\ne 0$, then the hyperplane $v\cdot(u-\ell(w))=0$ supports $\overline U$ at $\ell(w)$. In particular, if the sign of $v$ is chosen outward, so that $v\cdot(u-\ell(w))\le 0$ for $u\in U$, then the infimum of $-v\cdot u$ over $U$ is $-v\cdot\ell(w)$.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)
- [Domain of absolute convergence of a Laurent series](laurent-convergence-domain.md)
- [Minimal points of a Laurent expansion](minimal-point-of-a-laurent-expansion.md)

## Proof depends on

- [Nonremovable singularities of a reduced rational function](singular-locus-of-reduced-rational-function.md)
- [Tangent spaces at a smooth minimal point](tangent-spaces-at-a-smooth-minimal-point.md)
- [A real direction for the logarithmic gradient](real-direction-of-the-log-gradient.md)
- [Supporting hyperplane from a real logarithmic gradient](supporting-hyperplane-at-a-minimal-point.md)

## Proof outline

A minimal point is a point where $A/H$ is not holomorphic, so $H(w)=0$. If $\nabla H(w)=0$ then $G=0$, which is $1\cdot 0$. Otherwise the subspaces $K$ and $L$ of [Tangent spaces at a smooth minimal point](tangent-spaces-at-a-smooth-minimal-point.md) do not together span $\mathbb C^n$, so $G=\gamma v$ with $v$ real by [A real direction for the logarithmic gradient](real-direction-of-the-log-gradient.md). If $G\ne 0$ then $v\ne 0$, and the hyperplane through $\ell(w)$ with normal $v$ supports $\overline U$. For an outward $v$, $-v\cdot u\ge -v\cdot\ell(w)$ on $U$, and $\ell(w)$ lies in the closure of $U$ since $w$ lies on the boundary of $\ell^{-1}(U)$, so the infimum is $-v\cdot\ell(w)$.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, supporting hyperplanes, inward and outward normals and the logarithmic gradient, printed p. 175; Theorem 6.44(b) with its proof, printed pp. 176–177. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
