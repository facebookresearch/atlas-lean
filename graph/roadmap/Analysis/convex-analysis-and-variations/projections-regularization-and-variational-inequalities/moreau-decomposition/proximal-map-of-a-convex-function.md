# The proximal map of a lower semicontinuous convex function

Let $H$ be a real Hilbert space, $f : H \to (-\infty, \infty]$ convex, lower semicontinuous and not identically $+\infty$, and $\lambda > 0$. For every $v \in H$ the function $x \mapsto f(x) + \|x - v\|^2/(2\lambda)$ has a unique minimizer, written $\operatorname{prox}_{\lambda f}(v)$, and $x = \operatorname{prox}_{\lambda f}(v)$ exactly when $(v - x)/\lambda \in \partial f(x)$. For the indicator function of a nonempty closed convex set $C \subseteq H$, $\operatorname{prox}_{\lambda f}$ is the nearest-point projection onto $C$; for a constant $f$ it is the identity. On $H = \mathbb{R}^n$ these are the proximal maps of proximal algorithms.

## Depends on

- [The classes $\Gamma(H)$ and $\Gamma_0(H)$](gamma-zero.md)
- [Proximal point of a convex function](proximal-point.md)
- [Indicator function of a subset of a Hilbert space](indicator-function.md)
- [Subdifferential of a convex function](../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)
- [Nearest-point projection onto a convex set](../../../hilbert-spaces/hilbert-projection-theorem/convex-projection.md)

## Proof depends on

- [Nearest points coincide with the convex projection](../../../hilbert-spaces/hilbert-projection-theorem/convex-projection-eq-of-is-nearest-point.md)
- [Existence and uniqueness of the proximal minimizer](proximal-minimizer-exists-unique.md)
- [Membership of an indicator function in $\Gamma_0(H)$](indicator-in-gamma-zero.md)
- [The proximal point of an indicator is the nearest-point projection](proximal-indicator-is-projection.md)
- [The proximal map of a constant function is the identity](proximal-constant-is-identity.md)
- [Equivalence for proximal points of dual convex functions](dual-proximal-points-equivalence.md)
- [Fenchel conjugate](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)
- [Fenchel–Moreau theorem](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-moreau.md)
- [Subdifferential of a convex function](../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Expansion

- Prove that a function $f:H\to(-\infty,+\infty]$ other than the constant $+\infty$ belongs to [$\Gamma_0(H)$](gamma-zero.md) if and only if it is convex and lower semicontinuous (used without proof in Moreau, §2.a, p. 276).
- Prove that $\lambda f$ belongs to [$\Gamma_0(H)$](gamma-zero.md) whenever $f$ does and $\lambda>0$ (not covered in Moreau, §3).
- Prove that for $f\in\Gamma_0(H)$ and $\lambda>0$ the minimizer of $x\mapsto f(x)+\|x-v\|^2/(2\lambda)$ is the [proximal point](proximal-point.md) $\operatorname{prox}_{\lambda f}(v)$ (not covered in Moreau, §3).
- Prove that for $f\in\Gamma_0(H)$ with [Fenchel conjugate](../../optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md) $f^*$, $f(x)+f^*(y)=\langle x,y\rangle$ if and only if $y$ lies in the [subdifferential](../../optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md) $\partial f(x)$ (not covered in Moreau, §2.c, p. 277).

## Background

- [Variational inequality for the convex projection](../../../hilbert-spaces/hilbert-projection-theorem/convex-projection-variational.md): the indicator case: variational inequality for the projection onto a closed convex set.
- [Nearest points coincide with the convex projection](../../../hilbert-spaces/hilbert-projection-theorem/convex-projection-eq-of-is-nearest-point.md): the indicator case: nearest points coincide with the projection.

## Sources

- J.-J. Moreau, "Proximité et dualité dans un espace hilbertien", *Bulletin de la Société Mathématique de France* 93:273–299, 1965, <http://www.numdam.org/item/BSMF_1965__93__273_0/>, §3.a (Proposition: strict minimum), §3.b (notation $\operatorname{prox}_f$), §3.d (projection example) and §4.a (Proposition: $z = x + y$ with $f(x) + f^*(y) = \langle x, y\rangle$ iff $x = \operatorname{prox}_f z$)
- N. Parikh and S. Boyd, "Proximal algorithms", *Foundations and Trends in Optimization* 1(3), 2014, author version <https://web.stanford.edu/~boyd/papers/prox_algs.html>, §1.1, formulas (1.1)–(1.2), and §3.2 (finite-dimensional case)
