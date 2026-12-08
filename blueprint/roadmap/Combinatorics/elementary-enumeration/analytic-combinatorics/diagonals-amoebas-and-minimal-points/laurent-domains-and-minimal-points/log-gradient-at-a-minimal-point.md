# Logarithmic gradient at a minimal point

Let $A,H$ be real polynomials in $n\ge 1$ variables, relatively prime when viewed over $\mathbb C$, with $H\ne 0$, and fix a Laurent expansion of $A/H$ with nonempty open convergence domain $\ell^{-1}(U)$. Let $w\in(\mathbb C\setminus\{0\})^n$ be minimal for this expansion. The vector

$$G=(w_j\,\partial_j H(w))_{j=1}^n$$

can be written as $G=\gamma v$ with $\gamma\in\mathbb C\setminus\{0\}$ and $v\in\mathbb R^n$. If $G\ne 0$, then the hyperplane $v\cdot(u-\ell(w))=0$ supports $\overline U$ at $\ell(w)$. In particular, if the sign of $v$ is chosen outward, so that $v\cdot(u-\ell(w))\le 0$ for $u\in U$, then the infimum of $-v\cdot u$ over $U$ is $-v\cdot\ell(w)$.

## Expansion

For a nonzero gradient, work near a choice of coordinate logarithms of $w$. The equation $H(\exp \zeta)=0$ gives a smooth real level set whose tangent space is $\{q\in\mathbb C^n:G\cdot q=0\}$, using the complex bilinear dot product. If the real and imaginary rows of $G$ were independent, projection to the real parts would have surjective derivative on that tangent space: the imaginary components can solve the two real equations for any prescribed real parts. The local zero image would then contain a neighbourhood of $\ell(w)$ and meet $U$. In the remaining nonzero case the rows span one real line, so the projected tangent is exactly $v^\perp$.

To prove the support assertion, put $u_*=\ell(w)$. If the projected tangent contained $b-u_*$ for some $b\in U$, take a smooth level-set curve whose projected derivative is $b-u_*$. For a ball $B(b,\rho)\subset U$, convexity and $u_*\in\overline U$ put the ball of radius $t\rho$ about $u_*+t(b-u_*)$ inside $U$ for $0<t<1$. The projected curve differs from this centre by $o(t)$, so it would enter $U$, which contains no logarithmic image of a denominator zero. Thus the hyperplane misses the open convex base, which lies entirely on one side. Use closure to obtain the stated infimum with the outward sign.

## Depends on

- [Log-modulus fibres](log-modulus-fibre.md)
- [Domain of absolute convergence of a Laurent series](laurent-convergence-domain.md)
- [Minimal points of a Laurent expansion](minimal-point-of-a-laurent-expansion.md)

## Proof depends on

- [Logarithmic convexity of Laurent convergence](log-convex-laurent-convergence.md)
- [Nonremovable singularities of a reduced rational function](singular-locus-of-reduced-rational-function.md)
- [Surjective differential gives a submersion between finite-dimensional manifolds](../../../../../Geometry/differential-topology/submersions/submersion-at-of-surjective-mfderiv.md)
- [Regular level sets are locally parametrized by immersions](../../../../../Geometry/differential-topology/regular-level-sets/regular-level-set-local-parametrization.md)
- [Map nhds eq](../../../../../Geometry/differential-topology/submersions/map-nhds-eq.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, §6.4, logarithmic gradient and supporting normal conventions, and Theorem 6.44(b) with proof (only part (b)), printed pp. 175–177. <https://acsvproject.com/PemantleWilsonMelczer23.pdf>
