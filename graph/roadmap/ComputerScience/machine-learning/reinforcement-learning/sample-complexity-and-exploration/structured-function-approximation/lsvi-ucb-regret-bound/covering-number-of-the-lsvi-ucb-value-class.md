# Covering number of the LSVI-UCB value-function class

Let $d\ge 1$, let $\mathcal{S}$ be a state space and let $\mathcal{A}$ be a finite nonempty action set. Let $\phi:\mathcal{S}\times\mathcal{A}\to\mathbb{R}^d$ satisfy $\lVert\phi(x,a)\rVert_2\le 1$ for every $(x,a)$. Fix $H>0$, $L,B\ge 0$ and $\lambda>0$. Consider the class $\mathcal{V}$ of functions

$$
V_{w,b,\Lambda}(x)=\min\left\{
  \max_{a\in\mathcal{A}}\left[
    w^{\mathsf T}\phi(x,a)
    +b\sqrt{\phi(x,a)^{\mathsf T}\Lambda^{-1}\phi(x,a)}
  \right],H\right\},
$$

where $\lVert w\rVert_2\le L$, $b\in[0,B]$, and $\Lambda$ is a symmetric positive-definite $d\times d$ matrix with $\lambda_{\min}(\Lambda)\ge\lambda$. There is no lower truncation in this definition.

For $\varepsilon>0$, let $\mathcal{N}_\varepsilon$ be the covering number of $\mathcal{V}$ for the sup metric $\operatorname{dist}(V,V')=\sup_x|V(x)-V'(x)|$. Then

$$
\log\mathcal{N}_\varepsilon
\le d\log\left(1+\frac{4L}{\varepsilon}\right)
  +d^2\log\left(1+\frac{8\sqrt d\,B^2}{\lambda\varepsilon^2}\right).
$$

## Depends on

None.

## Proof depends on

- [Volumetric covering bound for Euclidean balls](../../../../../../Analysis/banach-spaces/geometry-of-banach-spaces/metric-and-nonlinear-geometry/euclidean-ball-net.md)

## Expansion

Put $A=b^2\Lambda^{-1}$. Writing $V_{w,A}$ for the same expression after this reparameterization, the maximum over actions and the upper truncation are contractions, and

$$
\operatorname{dist}(V_{w_1,A_1},V_{w_2,A_2})
\le\lVert w_1-w_2\rVert_2+\sqrt{\lVert A_1-A_2\rVert_{\mathrm F}}.
$$

Use an $\varepsilon/2$-cover of the radius-$L$ Euclidean ball for $w$ and an $\varepsilon^2/4$-cover in Frobenius norm of the radius-$\sqrt d\,B^2/\lambda$ ball for $A$. The volumetric covering bound and multiplication of the two cover sizes give the displayed inequality.

## Sources

- C. Jin, Z. Yang, Z. Wang and M. I. Jordan, "Provably Efficient Reinforcement Learning with Linear Function Approximation", *Proceedings of the 33rd Conference on Learning Theory*, PMLR 125, 2020. [Publisher version](https://proceedings.mlr.press/v125/jin20a.html). The numbering and formula follow Lemmas D.5–D.6, p. 28, of [arXiv:1907.05388v2](https://arxiv.org/abs/1907.05388v2).
