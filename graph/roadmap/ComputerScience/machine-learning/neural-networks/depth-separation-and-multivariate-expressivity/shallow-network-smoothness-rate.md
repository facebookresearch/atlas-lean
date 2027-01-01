# Shallow-network approximation rate on the smoothness unit ball

Fix positive integers $q,m$ and an infinitely differentiable function $\sigma:\mathbb R\to\mathbb R$ that is not a polynomial. Let $h$ belong to the smoothness unit ball $W_m^q$ on $I_q=[-1,1]^q$.

There is a constant $C>0$ such that for every $0<\delta<1$ one can choose a positive integer $M$ and a one-hidden-layer network $P\in S_{M,q}(\sigma)$ satisfying

$$
\max_{x\in I_q}|h(x)-P(x)|\le\delta,
\qquad M\le C\,\delta^{-q/m}.
$$

The constant may depend on $q,m,\sigma$ and the derivative norms of $h$, but not on $\delta$. For a bivariate constituent ($q=2$), the width bound is $M\le C\delta^{-2/m}$.

## Depends on

- [Smoothness unit ball on a cube](cube-smoothness-unit-ball.md)
- [Shallow ridge-network class with a fixed number of units](shallow-ridge-network-class.md)

## Proof depends on

- [Fixed-width shallow approximation of polynomials](fixed-width-shallow-polynomial-approximation.md)

## Expansion

Supply the quantitative bound on the degree needed to approximate $h$ by a polynomial in the uniform norm on $I_q$. Match its degree convention to the total-degree bound in the network approximation of polynomials.

## Sources

- T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda, and Q. Liao, *Why and when can deep-but not shallow-networks avoid the curse of dimensionality: a review*, International Journal of Automation and Computing 14(5) (2017), 503–519, read as [arXiv:1611.00740v5](https://arxiv.org/abs/1611.00740v5), §3.1, (1) and the following paragraph (PDF p. 3), §3.2, definitions of the two classes, §3.3, Theorem 1, (5), upper bound and notes attributing the rate to Mhaskar, and §3.4, first step of the proof of Theorem 2 for $q=2$ (PDF p. 5).
