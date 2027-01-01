# A Herglotz series with positive masses, locally finite real poles and summable $m_s/(1+s^2)$ converges locally normally off its poles and is differentiated termwise

Let $S\subset\mathbb R$ have only finitely many points in each bounded interval (it may be empty or finite), let $m_s>0$ for $s\in S$ with $\sum_{s\in S}m_s/(1+s^2)<\infty$, and let $a\in\mathbb R$ and $b\ge0$. For $s\in\mathbb R$ and $z\neq s$ write $\varphi_s(z)=\frac1{s-z}-\frac{s}{1+s^2}$.

**Lemma.** The series $\sum_{s\in S}m_s\varphi_s(z)$ converges absolutely at every $z\in\mathbb C\setminus S$ and [converges locally normally](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/converges-locally-normally-on.md) on the open set $\mathbb C\setminus S$. The function

$$
F(z)=a+bz+\sum_{s\in S}m_s\varphi_s(z)
$$

is complex differentiable on $\mathbb C\setminus S$, with

$$
F'(z)=b+\sum_{s\in S}\frac{m_s}{(s-z)^2}\qquad(z\in\mathbb C\setminus S).
$$

The set $S$ is closed and countable, so $\mathbb C\setminus S$ is open and the sums over $S$ may be taken along any enumeration of $S$.

## Depends on

- [Local normal convergence of a series of functions on a set](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/converges-locally-normally-on.md)
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Tail bound for the Herglotz kernel $1/(s-z)-s/(1+s^2)$ when $|z|\le R$ and $|s|\ge2R+1$](herglotz-kernel-tail-bound.md), for the summable majorants $2(1+R)m_s/(1+s^2)$ of $|m_s\varphi_s|$ and $4m_s/(1+s^2)$ of $m_s/|s-z|^2$ on $|z|\le R$, valid for all but finitely many $s$.
- [The Weierstrass bound for an indexed family](../../../sequences-and-series/convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md), for locally uniform convergence of the finite partial sums.
- [Locally uniform limits of holomorphic functions are holomorphic](../../cauchy-theory/locally-uniform-limit-of-holomorphic.md), for complex differentiability of the sum.
- [Termwise differentiation of locally normally convergent holomorphic series](../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/has-deriv-at-tsum.md), for the derivative formula; the derivative series converges by the second majorant.
- [Derivative of an integer power over a normed field](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-an-integer-power.md) and [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md), for $\varphi_s'(z)=1/(s-z)^2$, the derivative of $z\mapsto(s-z)^{-1}$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.
