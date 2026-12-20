# A nine-point certificate for a nonnegative ternary sextic

Let $H_d$ be the real vector space of homogeneous polynomials of degree $d$ in three variables. Write $\Sigma$ for the cone in $H_6$ consisting of finite sums of squares of elements of $H_3$. Suppose $p\in H_6$ is nonnegative on $\mathbb R^3$ but $p\notin\Sigma$.

There are two cubics $q_1,q_2\in H_3$ whose projective curves meet transversely in nine distinct points $\gamma_1,\ldots,\gamma_9\in\mathbb{CP}^2$. All nine are real, or exactly two are nonreal and conjugate to one another. For nonzero vector representatives $z_i\in\mathbb C^3$ of the $\gamma_i$, there are weights $\mu_i\in\mathbb C$ such that

$$
\ell(f)=\sum_{i=1}^9\mu_i f(z_i)\qquad(f\in H_6)
$$

is a real-valued, real-linear functional satisfying $\ell(s)\ge0$ for every $s\in\Sigma$ and $\ell(p)<0$. The nine points are common zeros of $q_1$ and $q_2$; they need not be zeros of $p$.

## Depends on

- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md) describes zeros on projective space; the cubics vanish at the points, while the functional evaluates each sextic on chosen vector representatives.
- [Finite sums of squares](../../../rings-and-fields/sums-of-squares-and-orderable-fields/sum-of-squares.md) is used here with real cubic forms as the summands before squaring.

## Proof depends on

- Theorem 2.7 (p. 7) gives a three-dimensional kernel for the quadratic form $q\mapsto\ell(q^2)$ of the separating extreme ray chosen in §5: this ray cannot be a positive multiple of a real point evaluation because $p$ is nonnegative.
- Lemma 2.8 (pp. 7–8) chooses two real linear combinations from the system of parameters in that kernel whose projective curves intersect transversely.
- Lemma 4.1 (pp. 11–12) recovers the separating functional up to scale from evaluations at the intersection points, using the Cayley–Bacharach relation for cubic values there.
- Corollary 4.4 (p. 13) bounds the nonreal part of this transverse intersection by one conjugate pair.

## Expansion

Formalize the existence of the two cubics and of the separating functional, with its inequalities on the entire cone and on the specified sextic.

## Sources

- Grigoriy Blekherman, [*Nonnegative polynomials and sums of squares*](https://doi.org/10.1090/S0894-0347-2012-00733-4), *J. Amer. Math. Soc.* **25** (2012), no. 3, 617–635. Locators refer to [arXiv:1010.3465v2](https://arxiv.org/pdf/1010.3465v2): §1.1 and Theorem 1.1, p. 2; Theorem 2.7 and Lemma 2.8, pp. 7–8; Lemma 4.1, pp. 11–12; Corollary 4.4 and the proof in §5, p. 13.
