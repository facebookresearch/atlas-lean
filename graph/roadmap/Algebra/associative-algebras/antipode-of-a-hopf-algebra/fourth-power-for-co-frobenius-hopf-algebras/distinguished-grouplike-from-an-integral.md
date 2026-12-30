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

## Depends on

- [The co-Frobenius condition in terms of integrals in the dual](integrals-in-the-linear-dual.md)
- The counit and coproduct equations for `IsGroupLikeElem`.

## Proof depends on

- The one-dimensional integral spaces and the construction in §1.1, p. 3, leading to (1.8).
- The two antipode identities giving the inverse of a grouplike element.

## Expansion

Establish the grouplike equations for $b$ and both integral identities in (1.8). Track the normalization $\lambda(a)=1$ and the independence of the result from $a$ and $\lambda$. The element obtained directly from $a$ is $g^{-1}$, not $g$.

## Sources

- Margaret Beattie, Daniel Bulacu and Blas Torrecillas, [*Radford’s $S^4$ formula for co-Frobenius Hopf algebras*](https://arxiv.org/pdf/math/0511535v2), arXiv:math/0511535v2 (2 June 2006), §1.1, p. 3, the construction preceding (1.8), both identities in (1.8) and the convention following them.
- The [arXiv listing](https://arxiv.org/abs/math/0511535) states that the paper was accepted for publication in the *Journal of Algebra* (v2 dated 2 June 2006; listing read 19 December 2026). Journal edition: [*Journal of Algebra* **307** (2007), no. 1, 330–342](https://doi.org/10.1016/j.jalgebra.2006.06.004), Zbl 1115.16016 (not read; unverified).
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`IsGroupLikeElem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Coalgebra/GroupLike.lean#L37-L41 "IsGroupLikeElem"), [`IsGroupLikeElem.antipode_mul_cancel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopfAlgebra/GroupLike.lean#L26-L28 "IsGroupLikeElem.antipode_mul_cancel"), [`IsGroupLikeElem.mul_antipode_cancel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HopfAlgebra/GroupLike.lean#L30-L32 "IsGroupLikeElem.mul_antipode_cancel").
