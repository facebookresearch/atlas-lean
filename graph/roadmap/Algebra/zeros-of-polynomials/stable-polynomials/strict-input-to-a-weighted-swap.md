# A weighted swap with a strictly stable input

For real $0\le\theta\le1$, write

$$
(T_\theta h)(x,y)=\theta h(x,y)+(1-\theta)h(y,x).
$$

Let $h\in\mathbb C[x,y]$ have degree at most one in each variable. Suppose $h(x,y)\ne0$ whenever $\operatorname{Im}x\ge0$ and $\operatorname{Im}y\ge0$. Then

$$
(T_\theta h)(x,y)\ne0\qquad(\operatorname{Im}x>0,\ \operatorname{Im}y>0).
$$

The hypothesis uses the closed upper half-plane and the conclusion uses the open one.

## Depends on

- [Averaging a polynomial with a transposition](averaging-a-polynomial-with-a-transposition.md)
- [Stable polynomials](is-stable.md)

## Proof depends on

- [Real polynomial pencils and complex stability](real-pencils-and-complex-stability.md)
- [A weighted swap preserves bivariate real stability](real-stability-under-a-weighted-swap.md)
- [Nonconstant complex polynomials have a root](../real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md)

## Expansion

Pass to real and imaginary coefficient polynomials and their real pencil. For the sign choice, compare the two diagonal specializations using conjugation. Treat a constant diagonal separately before invoking the existence of a root.

## Sources

- Julius Borcea, Petter Brändén and Thomas M. Liggett, [*Negative dependence and the geometry of polynomials*](https://arxiv.org/pdf/0707.2340v2), arXiv:0707.2340v2 (2008), §4.4, Theorem 4.21, p. 29, and the strictly stable case in the proof of Theorem 4.20, p. 30. The [version record](https://arxiv.org/abs/0707.2340v2) identifies this as the final version for *J. Amer. Math. Soc.*
- Mathlib: [Complex.exists_root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Polynomial/Basic.lean#L37 "Complex.exists_root") for the existence of a root of a complex polynomial of positive degree.
