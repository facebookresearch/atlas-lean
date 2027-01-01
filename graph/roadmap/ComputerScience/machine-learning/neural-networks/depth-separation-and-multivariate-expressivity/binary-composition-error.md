# Uniform error at one binary composition

Write $I=[-1,1]$ and $\|g\|_\infty=\max_{x\in I^2}|g(x)|$ for continuous functions on the square. Fix an integer $m\ge 1$ and an infinitely differentiable nonpolynomial activation $\sigma:\mathbb R\to\mathbb R$.

There is a constant $C>0$ with the following property. Let $h,h_1,h_2:I^2\to I$ belong to $W_m^2$. For a positive integer $M$, take $P,P_1,P_2\in S_{M,2}(\sigma)$. Suppose the two inner networks satisfy $P_1(I^2)\subseteq I$ and $P_2(I^2)\subseteq I$. If $\delta>0$ and

$$
\|h-P\|_\infty\le\delta,\qquad
\|h_1-P_1\|_\infty\le\delta,\qquad
\|h_2-P_2\|_\infty\le\delta,
$$

then

$$
\max_{u,v\in I^2}
\bigl|h(h_1(u),h_2(v))-P(P_1(u),P_2(v))\bigr|\le C\delta.
$$

## Depends on

- [Smoothness unit ball on a cube](cube-smoothness-unit-ball.md)
- [Shallow ridge-network class with a fixed number of units](shallow-ridge-network-class.md)

## Proof depends on

- [Lipschitz continuity of smooth bivariate constituents](bivariate-constituent-lipschitz.md)

## Sources

- T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda, and Q. Liao, *Why and when can deep-but not shallow-networks avoid the curse of dimensionality: a review*, International Journal of Automation and Computing 14(5) (2017), 503–519, read as [arXiv:1611.00740v5](https://arxiv.org/abs/1611.00740v5), §3.2, cube and network classes (PDF p. 5), and §3.4, proof of Theorem 2, the estimate for three constituents (PDF pp. 5–6). The two range hypotheses make explicit the domain needed for $h(P_1,P_2)$ in that estimate; they are not conclusions about the approximating networks.
