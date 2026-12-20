# Existence and uniqueness of the portfolio contagion fixed point

Under the boundedness and weak marginal convergence assumptions of the self-exciting portfolio model, let $\pi$ be the limiting probability law on the firm-type space $\mathcal P=[0,\infty)^4\times\mathbb R$ and $\Lambda_\circ$ the limiting probability law on $[0,\infty)$ of initial intensities. For $p=(\alpha,\bar\lambda,\sigma,\beta^C,\beta^S)$, $x\ge 0$, and a nonnegative continuous function $q$ on $[0,\infty)$, put

$$
H_p(t,x;q)=x b_p(t)+\int_0^t b_p(t-r)\bigl(q(r)+\alpha\bar\lambda\bigr)\,dr.
$$

There is exactly one nonnegative continuous function $Q$ on $[0,\infty)$ satisfying, for every $t\ge 0$,

$$
Q(t)=\int_{\mathcal P\times[0,\infty)}\beta^C\,\partial_t H_p(t,x;Q)\,e^{-H_p(t,x;Q)}\,(\pi\otimes\Lambda_\circ)(d(p,x)).
$$

The derivative at $t=0$ is taken from the right.

## Depends on

- [Self-exciting default intensities in a large portfolio](self-exciting-default-intensities-in-a-large-portfolio.md)
- [Riccati coefficient for default survival](default-survival-riccati-coefficient.md)

## Proof depends on

None.

## Sources

- K. Giesecke, K. Spiliopoulos and R. B. Sowers, “Default clustering in large portfolios: typical events”, The Annals of Applied Probability 23(1) (2013), 348–385, doi:10.1214/12-AAP845, arXiv:1104.1773v3, Lemma 4.1, equation (4.3), and Section 10.3.
