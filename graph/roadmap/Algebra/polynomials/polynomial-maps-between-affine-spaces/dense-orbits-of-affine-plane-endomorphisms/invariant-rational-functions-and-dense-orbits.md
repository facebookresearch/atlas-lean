# Invariant rational functions and dense forward orbits in the affine plane

Let $k$ be an algebraically closed field of characteristic zero. Let $f=(F_1,F_2)$ be a polynomial endomorphism of $\mathbb A^2_k$, and suppose it is dominant, meaning that its image is Zariski dense. Dominance makes substitution by $F_1,F_2$ a pullback on the function field $k(x,y)$.

Suppose the only rational functions fixed by this pullback are constants:

$$
\{g\in k(x,y): g(F_1,F_2)=g(x,y)\}=k.
$$

Then there is a point $a\in k^2$ whose forward orbit $\{f^n(a):n\ge 0\}$ has Zariski closure equal to the whole plane $\mathbb A^2_k$. Here $f^0$ is the identity. The hypothesis tests equality in the function field, not only invariance of polynomials in $k[x,y]$.

## Depends on

- [Regular functions](../regular-function.md) describes $f$ by its two coordinate polynomials; [Evaluation respects composition](../comp-aeval.md) identifies evaluating the iterates with successively applying $f$ to the starting point.
- [Zariski Closure](../../../../AlgebraicGeometry/varieties-and-projective-geometry/tangent-spaces-multiplicities-and-jets/affine-tangent/zariski-closure.md) describes the orbit closure as the common zero locus of the polynomials vanishing on the orbit.
- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md) and [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md) give the two hypotheses on the base field $k$.
- [Forward orbit](../../../../Dynamics/topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md) defines the set $\{f^n(a):n\ge 0\}$ whose Zariski closure the conclusion concerns.

## Proof depends on

- Section 6 (arXiv v3, pp. 10–12) uses attraction at infinity to find dense orbits in the cases of Lemmas 6.1 and 6.2, and Proposition 6.3 applies Lemma 6.2 on a suitable compactification.
- Corollary 7.2 (v3, p. 13) settles the case of a [Birational map](../../../../AlgebraicGeometry/varieties-and-projective-geometry/rational-maps-and-birational-maps/birational-maps-and-the-cremona-group/birational-map.md): its proof uses Proposition 7.1 to obtain a nonconstant invariant rational function if there is no dense orbit.
- In the remaining case, §8 (v3, pp. 13–14) passes to an iterate fixing a boundary divisor pointwise and finds a dense orbit unless there are infinitely many distinct invariant curves meeting that divisor in the construction.
- Lemma 8.1 (v3, p. 14, proof pp. 15–17) reduces this infinite family to a subsequence of bounded degree unless the theorem already holds; the incidence family for the bounded-degree case then gives an invariant rational function on the plane (§8, pp. 14–15).

## Expansion

Formalize the pullback on $k(x,y)$ for a dominant polynomial plane map and the implication from its fixed field being $k$ to the existence of a $k$-point with dense forward orbit.

## Sources

- Junyi Xie, [*The existence of Zariski dense orbits for polynomial endomorphisms of the affine plane*](https://doi.org/10.1112/S0010437X17007187), *Compositio Mathematica* **153** (2017), no. 8, 1658–1672. Locators for [arXiv:1510.07684v3](https://arxiv.org/abs/1510.07684v3): Theorem 1.1 and the rational-function hypothesis, p. 1; §§6–7, pp. 10–13; proof of Theorem 1.1 and Lemma 8.1, §8, pp. 13–17.
