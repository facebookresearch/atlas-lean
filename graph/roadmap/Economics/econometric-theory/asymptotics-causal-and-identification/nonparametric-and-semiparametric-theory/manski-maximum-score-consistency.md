# Manski maximum score identification and consistency

Under a conditional median restriction and a continuous regressor with full support, binary response coefficients are identified up to scale and the maximum score estimator is strongly consistent, with no restriction on the form of heteroskedasticity.

**Setting.** Let $(Y_i,X_i)$ be i.i.d. with $Y=\mathbf{1}\{X^\top\beta+U>0\}$, $\beta\neq 0$, and assume: (a) $\Pr(U>-X^\top\beta\mid X)>1/2$ when $X^\top\beta>0$, and $\Pr(U>-X^\top\beta\mid X)<1/2$ when $X^\top\beta<0$, almost surely; for example, zero is a conditional median and the conditional CDF is continuous and strictly increasing on a neighborhood of zero; (b) the support of $X$ is not contained in a proper linear subspace of $\mathbb{R}^k$; (c) for some component $X_1$ with $\beta_1\neq 0$, the conditional law of $X_1$ given the other components has an everywhere positive density on $\mathbb{R}$ for almost every value of those components.

**Theorem (Manski 1975, 1985).** Let $S(b)=E[(2Y-1)\mathbf{1}\{X^\top b\ge 0\}]$. Then $\beta/\lVert\beta\rVert$ is the unique maximizer of $S$ on the unit sphere, and every measurable

$$
\hat b_n\in\arg\max_{\lVert b\rVert=1}\frac{1}{n}\sum_{i=1}^n(2Y_i-1)\mathbf{1}\{X_i^\top b\ge 0\}
$$

satisfies $\hat b_n\to\beta/\lVert\beta\rVert$ almost surely.

## Depends on

- [Single-index and semiparametric binary response models](single-index-binary-response-model.md)

## Proof depends on

None.

## Expansion

- Show $E[2Y-1\mid X]$ has the sign of $X^\top\beta$ under the median restriction, so $S$ is maximized at $\beta/\lVert\beta\rVert$.
- Use conditions (b) and (c) to show any other unit vector misclassifies a set of positive probability, giving uniqueness.
- Prove a uniform strong law over half-space indicators and conclude by the argmax consistency argument.

## Sources

- C. F. Manski (1975), [Maximum score estimation of the stochastic utility model of choice](https://doi.org/10.1016/0304-4076(75)90032-9), Journal of Econometrics 3, 205-228.
- C. F. Manski (1985), [Semiparametric analysis of discrete response](https://doi.org/10.1016/0304-4076(85)90009-0), Journal of Econometrics 27, 313-333.
