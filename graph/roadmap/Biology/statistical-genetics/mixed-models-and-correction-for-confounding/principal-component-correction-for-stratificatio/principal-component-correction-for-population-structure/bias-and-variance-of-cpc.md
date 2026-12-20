# Bias and variance of corrected population correction (CPC) with distinct positive singular values

Let $n,p$ be nonnegative integers. On a probability space let $Y=X\beta+\varepsilon$, where $X\in\mathbb R^{n\times(p+1)}$ and $\beta\in\mathbb R^{p+1}$ are fixed, each column of $X$ has sum zero and Euclidean norm one, and $\varepsilon\sim N(0,\sigma^2 I_n)$ for $\sigma\in\mathbb R$. Write $x=X_{\cdot 1}$ for the tested variant, and remove its column and coefficient to obtain $X_{(-1)}$ and $\beta_{(-1)}$.

Take a compact singular value decomposition $X_{(-1)}=U\Sigma V^\top$ of rank $r$. The matrices $U\in\mathbb R^{n\times r}$ and $V\in\mathbb R^{p\times r}$ have orthonormal columns. The diagonal entries of $\Sigma$ are positive and strictly decreasing. Put $\gamma=\Sigma V^\top\beta_{(-1)}$.

For an integer $0\le k\le r$, let $A=U_{1:k}$ consist of the first $k$ columns of $U$. Assume $D=x^\top x-\|x^\top A\|_2^2>0$. The CPC estimate $\hat\alpha$ is the coefficient of $x$ in the [ordinary least-squares fit](../../../../../Probability/linear-models-multivariate/ordinary-least-squares/sampling-properties-of-the-ordinary-least-square/ols-estimator.md) of $Y$ on $[x,A]$ without an intercept. Its [bias](../../../../../Probability/statistical-estimation/bias-and-mean-squared-error-of-estimators/bias.md) for the first coefficient and its variance satisfy

$$\mathbb E[\hat\alpha]-\beta_1=\frac{\sum_{j=k+1}^r (x^\top U_{\cdot j})\gamma_j}{D},\qquad \mathrm{Var}(\hat\alpha)=\frac{\sigma^2}{D}.$$

For $k=0$ only $x$ enters the fit. For $k=r$ the sum is empty and equals zero. Both conventions apply when $r=0$.

## Sources

- The Tien Mai and Pierre Alquier, *Understanding the population structure correction regression*, [arXiv:2108.05655v1](https://arxiv.org/abs/2108.05655v1) (2021), §§2.1, 2.3–2.4, Theorem 1, §3.2 (normalisation) and Appendix A.1, (9)–(10).
- The Tien Mai and Pierre Alquier, “Understanding the Population Structure Correction Regression”, *Proceedings of the 4th International Conference on Statistics: Theory and Applications (ICSTA 2022)*, Avestia Publishing (2022), paper 114, DOI 10.11159/icsta22.114 (not read; unverified).
