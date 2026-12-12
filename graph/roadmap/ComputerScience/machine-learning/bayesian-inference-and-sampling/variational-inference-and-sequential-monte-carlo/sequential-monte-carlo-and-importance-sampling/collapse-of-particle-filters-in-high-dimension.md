# Weight collapse of importance sampling and particle filters in high dimension

For Gaussian priors and observations with the spectrum of the observed covariance bounded away from zero and infinity, importance sampling with likelihood weights collapses onto a single particle unless the logarithm of the sample size grows at least like the effective observation dimension divided by its logarithm.

**Theorem (Bickel–Li–Bengtsson).** Let $X\sim N(0,\Sigma)$ on $\mathbb{R}^p$ and $Y=HX+\varepsilon$ with $\varepsilon\sim N(0,I_d)$ independent, let $X_1,\dots,X_n$ be i.i.d. copies of $X$ independent of $(X,Y)$, and let $w_i=\exp(-\|Y-HX_i\|^2/2)/\sum_{l\le n}\exp(-\|Y-HX_l\|^2/2)$. Let $d'=\mathrm{rank}(H\Sigma H^\top)$ and $\lambda_1^2\ge\dots\ge\lambda_{d'}^2$ the positive eigenvalues of $\mathrm{Cov}(HX)=H\Sigma H^\top$. Assume, as $d'\to\infty$,

- (A1) there is $\delta>0$ with $1/\delta\ge\lambda_1\ge\dots\ge\lambda_{d'}>\delta$;
- (A2) $\tau_{d'}^2=\frac2{d'}\sum_{j\le d'}(3\lambda_j^4+2\lambda_j^2)\to\sigma^2>0$.

If $n=n(d')$ satisfies $\frac{\log n\,\log d'}{d'}\to0$, then $\max_{i\le n}w_i\to1$ in probability, the probability being under the joint law of $Y$ and the particles.

Contrapositively, avoiding collapse requires that $\log n\,\log d'/d'$ not tend to zero, so $n$ must grow at least like $\exp(c\,d'/\log d')$ along subsequences, nearly exponentially in the effective observation dimension $d'$. Without a spectrum condition such as (A1)–(A2), independence of coordinates alone does not give the normal approximation in the extreme tail that the argument needs.

## Expansion

Diagonalize $\mathrm{Cov}(HX)=H\Sigma H^\top$ and write $\|Y-HX_i\|^2=\sum_{j\le d'}\lambda_j^2W_{ij}^2+R$, where $R$ does not depend on $i$ and, given $Y$, the $W_{ij}$ are independent normal with means $\mu_j$ determined by $Y$. Standardize to $S_i$ and write $\max_iw_i=1/(1+T_n)$ with $T_n=\sum_{\ell\ge2}e^{-\sigma_{d'}\sqrt{d'}(S_{(\ell)}-S_{(1)})}$ over the order statistics. Using normal approximations with moderate-deviation control of the lower tail of $S_i$ (valid under (A1)–(A2) given the $\mu_j$, which satisfy $\max_j|\mu_j|=O_P(\sqrt{\log d'})$), show $E\,T_n\to0$ when $\log n\,\log d'/d'\to0$, and conclude by Markov's inequality.

## Depends on

- [Convergence of the bootstrap particle filter](../../../../../Probability/statistical-estimation/data-assimilation/bootstrap-particle-filter-convergence.md)
- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Proof depends on

- [Convergence of the bootstrap particle filter](../../../../../Probability/statistical-estimation/data-assimilation/bootstrap-particle-filter-convergence.md)
- [Importance sampling is unbiased](../../monte-carlo-and-importance-sampling/integral-is-estimate.md)

## Sources

- P. Bickel, B. Li and T. Bengtsson, *Sharp failure rates for the bootstrap particle filter in high dimensions*, in Pushing the Limits of Contemporary Statistics: Contributions in Honor of Jayanta K. Ghosh, IMS Collections 3 (2008), 318–329, <https://doi.org/10.1214/074921708000000228>.
- C. Snyder, T. Bengtsson, P. Bickel and J. Anderson, *Obstacles to high-dimensional particle filtering*, Monthly Weather Review 136(12) (2008), 4629–4640, <https://doi.org/10.1175/2008MWR2529.1>.
