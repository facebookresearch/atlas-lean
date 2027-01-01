# Covering number of clipped pessimistic value functions

Let $S$ and $A$ be nonempty state and action sets, $H,d$ positive integers, and $\phi:S\times A\to\mathbb R^d$ a feature map with $\|\phi(x,a)\|_2\le1$. Fix $R,B\ge0$, $\lambda>0$ and a stage $h\in\{1,\ldots,H\}$. Consider the class of functions on $S$ of the form

$$
x\longmapsto \max_{a\in A}\max\left\{0,\min\left\{
\phi(x,a)^\top w-b\sqrt{\phi(x,a)^\top M^{-1}\phi(x,a)},\ H-h+1\right\}\right\}.
$$

The parameters are $w\in\mathbb R^d$ with $\|w\|_2\le R$, $0\le b\le B$, and a real symmetric $d\times d$ matrix $M$ with all eigenvalues at least $\lambda$. The maximum is understood to be attained at each state.

For $\varepsilon>0$ let $N_h(\varepsilon;R,B,\lambda)$ be the least size of a set $\mathcal C$ of real functions on $S$ such that every member $V$ of the class has some $W\in\mathcal C$ with $\sup_{x\in S}|V(x)-W(x)|\le\varepsilon$; the members of $\mathcal C$ need not belong to the class. With natural logarithms,

$$
\log N_h(\varepsilon;R,B,\lambda)
\le d\log(1+4R/\varepsilon)+d^2\log\left(1+\frac{8\sqrt d\,B^2}{\lambda\varepsilon^2}\right).
$$

## Depends on

None.

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, Definition 4.3; [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §E.2, (E.9) and Lemma E.3. See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), Appendix B.2, Lemma B.3.
- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, [*Provably Efficient Reinforcement Learning with Linear Function Approximation*](https://arxiv.org/abs/1907.05388v2), arXiv:1907.05388v2, Lemmas D.5 and D.6, p. 28 (the covering argument cited by Lemma E.3, with an added bonus in Lemma D.6).
