# Coefficients of the Hermite differential expression

**Lemma (Lebl, §7.2, Example 7.2.3, p. 339).** Let $n\in\mathbb{R}$, let $r>0$ be real, and let $(a_k)_{k=0}^{\infty}$ be a sequence of real numbers. Suppose $y(x)=\sum_{k=0}^{\infty}a_kx^k$ converges for every real $x\in(-r,r)$. Then $y$ is twice differentiable on $(-r,r)$, the series on the right below converges for every $x\in(-r,r)$, and on that interval

$$y''(x)-2xy'(x)+2ny(x)=2a_2+2na_0+\sum_{k=1}^{\infty}\bigl((k+2)(k+1)a_{k+2}-2ka_k+2na_k\bigr)x^k.$$

Lebl’s radius-of-convergence result for termwise differentiation (§7.1.4, p. 331), applied twice, gives each formally differentiated series the same radius as the original. Thus all three series converge absolutely at each real $0<\rho<r$ by Theorem 7.1.1 (§7.1.2, p. 328). On the closed complex disc $|z|\le\rho$, the modulus of each monomial term is bounded by the modulus of that term at $\rho$. The absolute sums at $\rho$ therefore give summable bounds on the whole closed disc, proving local normal convergence on $|z|<r$.

Let $Y(z)=\sum_{k=0}^{\infty}a_kz^k$ on $|z|<r$. The linked termwise differentiation results apply first to the original monomials and then to their derivatives, so $Y'$ and $Y''$ are the sums of the two formally differentiated series. On the real interval these sums are real and $Y(x)=y(x)$. Taking the difference quotients of $Y$ and $Y'$ along the real axis gives

$$y'(x)=\sum_{k=1}^{\infty}ka_kx^{k-1},\qquad y''(x)=\sum_{k=2}^{\infty}k(k-1)a_kx^{k-2}.$$

Reindexing the second derivative gives coefficient $(k+2)(k+1)a_{k+2}$ at degree $k\ge0$. Multiplying the first derivative by $-2x$ gives coefficient $-2ka_k$ at degree $k\ge1$ and no constant term. Adding the coefficients of $2ny$ gives the displayed identity, with constant term $2a_2+2na_0$ as in Lebl’s substitution (Example 7.2.3, p. 339). The reindexing and series arithmetic (§7.1.4, p. 332) combine series that converge absolutely at each such $x$, so the resulting series converges there as well.

## Depends on

- [Hermite’s equation and its normalized series at zero](hermite-equation-at-zero.md)

## Proof depends on

- [Termwise differentiation of locally normally convergent holomorphic series](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md): applied to the original monomials on the complex disc, gives $Y'$ as the sum of their derivatives; applied again to the family of first derivatives, gives $Y''$ as the sum of the second derivatives.
- [Derivative series of a locally normally convergent holomorphic series](../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/deriv.md): gives only the local normal convergence of the family of first derivatives, which the second application of termwise differentiation needs.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.12, §7.2, Example 7.2.3, p. 339 (substitution and coefficient calculation); §7.1.4, pp. 331–332 (termwise differentiation, its radius of convergence, reindexing, and series arithmetic); §7.1.2, Theorem 7.1.1, p. 328 (absolute convergence inside the radius).
