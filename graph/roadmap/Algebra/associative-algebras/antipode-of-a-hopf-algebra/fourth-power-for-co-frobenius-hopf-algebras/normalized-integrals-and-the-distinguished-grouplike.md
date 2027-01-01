# The distinguished grouplike from a normalized integral value

Let $H$ be a Hopf algebra over a field $k$, with coproduct $\Delta(h)=\sum h_1\otimes h_2$, counit $\varepsilon$ and antipode $S$. Fix a nonzero left integral $\lambda\in H^*=\operatorname{Hom}_k(H,k)$, so $\sum h_1\lambda(h_2)=\lambda(h)1$ for every $h\in H$. Choose $a\in H$ with $\lambda(a)=1$. Then

$$
b=\sum\lambda(a_1)a_2
$$

is grouplike, meaning $\Delta(b)=b\otimes b$ and $\varepsilon(b)=1$. Write $g=b^{-1}=S(b)$ for the distinguished grouplike of $H$. For every left integral $\mu\in H^*$, right integral $\Lambda\in H^*$ and $h\in H$,

$$
\sum\mu(h_1)h_2=\mu(h)g^{-1},\qquad
\sum h_1\Lambda(h_2)=\Lambda(h)g.
$$

In particular, the expression formed directly from $a$ is $b=g^{-1}$. Both $b$ and $g$
are independent of the choice of the nonzero left integral $\lambda$ and the element $a$
subject to $\lambda(a)=1$. No finite-dimensionality assumption is made.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Linear map](../../../modules/linear-map.md)
- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md)
- [The co-Frobenius condition in terms of integrals in the dual](integrals-in-the-linear-dual.md)
- [Grouplike elements of a coalgebra](grouplike-elements-of-a-coalgebra.md)

## Proof depends on

- [Separation in the second argument of a left integral pairing](left-integral-pairing.md)
- [Comparing left and right integrals in the full dual](comparing-dual-integrals.md)

## Related results

- [The Nakayama automorphism in terms of the inverse antipode](nakayama-automorphism-via-inverse-antipode.md)

## Sources

- Margaret Beattie, Daniel Bulacu and Blas Torrecillas, [*Radford’s $S^4$ formula for co-Frobenius Hopf algebras*](https://arxiv.org/pdf/math/0511535v2), arXiv:math/0511535v2 (2 June 2006), §1.1, p. 3, the construction preceding (1.8), both identities in (1.8) and the convention following them (not read; unverified).
- The earlier citation records a 19 December 2026 reading of the [arXiv listing](https://arxiv.org/abs/math/0511535) reporting acceptance for publication in the *Journal of Algebra* (v2 dated 2 June 2006) (not read; unverified). Journal edition: [*Journal of Algebra* **307** (2007), no. 1, 330–342](https://doi.org/10.1016/j.jalgebra.2006.06.004), Zbl 1115.16016 (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IsGroupLikeElem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Coalgebra/GroupLike.lean#L37-L41 "IsGroupLikeElem"), [`IsGroupLikeElem.antipode_mul_cancel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopfAlgebra/GroupLike.lean#L26-L28 "IsGroupLikeElem.antipode_mul_cancel"), [`IsGroupLikeElem.mul_antipode_cancel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopfAlgebra/GroupLike.lean#L30-L32 "IsGroupLikeElem.mul_antipode_cancel").
