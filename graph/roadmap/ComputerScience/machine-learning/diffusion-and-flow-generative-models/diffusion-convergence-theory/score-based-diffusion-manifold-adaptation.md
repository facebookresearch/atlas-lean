# Wasserstein convergence of diffusion models under the manifold hypothesis

For data on a compact set, for example a compact submanifold of lower dimension, score-based diffusion that is stopped early converges in $W_1$, with an error bound that is exponential in the reciprocal of the stopping time.

Let $q$ be a probability measure on $\mathbb R^d$. Assume:

- (A1) $q$ is supported on a compact set $\mathcal M\subset\mathbb R^d$ with $0\in\mathcal M$; put $D=\operatorname{diam}(\mathcal M)$;
- (A2) the forward process is $dX_t=-\beta_tX_t\,dt+\sqrt{2\beta_t}\,dB_t$ with $X_0\sim q$, where $t\mapsto\beta_t$ is continuous and non-decreasing with $1/\bar\beta\le\beta_t\le\bar\beta$ on $[0,T]$; write $q_t$ for the law of $X_t$ and $\sigma_t^2=1-\exp(-2\int_0^t\beta_s\,ds)$;
- (A3) the score approximation $s\in C([0,T]\times\mathbb R^d,\mathbb R^d)$ satisfies $\|s(t,x)-\nabla\log q_t(x)\|\le M(1+\|x\|)/\sigma_t^2$ for all $t\in(0,T]$ and $x\in\mathbb R^d$;
- (A4) the step sizes $\gamma_0,\dots,\gamma_K>0$ satisfy $\gamma_0+\dots+\gamma_K=T$; with $t_0=0$ and $t_{k+1}=t_k+\gamma_k$ they satisfy $\gamma_k\sup_{v\in[T-t_{k+1},T-t_k]}\beta_v/\sigma_v^2\le\delta\le1/2$ for $k<K$; and the last one is $\gamma_K=\varepsilon$, so that $t_K=T-\varepsilon$ and $\varepsilon$ is the early-stopping time.

The *discretized backward process* starts at $Y_0\sim\mathcal N(0,I_d)$ and is defined for $0\le k<K$ by

$$
Y_{k+1}=Y_k+\gamma_{1,k}\bigl(Y_k+2\,s(T-t_k,Y_k)\bigr)+\sqrt{2\gamma_{2,k}}\,Z_k,
$$

where $Z_0,Z_1,\dots$ are independent standard Gaussian vectors, independent of $Y_0$, and

$$
\gamma_{1,k}=\exp\Bigl(\int_{T-t_{k+1}}^{T-t_k}\beta_s\,ds\Bigr)-1,\qquad
\gamma_{2,k}=\frac12\Bigl(\exp\Bigl(2\int_{T-t_{k+1}}^{T-t_k}\beta_s\,ds\Bigr)-1\Bigr).
$$

If $T\ge2\bar\beta(1+\log(1+D))$ and $\varepsilon,M,\delta\le1/32$, then

$$
W_1(\mathcal L(Y_K),q)\le D_0\Bigl(e^{\kappa/\varepsilon}(M+\delta^{1/2})/\varepsilon^2+e^{\kappa/\varepsilon}e^{-T/\bar\beta}+\varepsilon^{1/2}\Bigr),
$$

with $\kappa=D^2(1+\bar\beta)/2$ and $D_0=C(1+\bar\beta)^7(1+d+D^4)(1+\log(1+D))$ for a numerical constant $C$.

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Score of a density](../sampling-guarantees-for-score-based-diffusion-mo/log-density-score.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)

## Proof depends on

- [Score and Hessian bounds along the forward process for compactly supported data](score-bounds-for-compactly-supported-data.md)
- [Total variation and Wasserstein distance between singular data and its smoothed law](early-stopping-distances-for-singular-data.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Exponential Wasserstein-2 contraction of the Ornstein–Uhlenbeck semigroup](ou-forward-wasserstein-exponential-contraction.md)

## Expansion

1. Check the statement clause by clause against Theorem 1 of the cited paper, including the recursion (5) that defines $Y_0,\dots,Y_K$.
2. Give a page to the comparison of the discretized backward process with the exact one between the times $\varepsilon$ and $T$, where the Hessian bound produces the factor $e^{\kappa/\varepsilon}$.
3. Give a page to the choice of the constants $\kappa$ and $D_0$.
4. Carry the bounds of the two linked pages, which are stated for $\beta_t=1$, to a general schedule by the change of time $t\mapsto\int_0^t\beta_s\,ds$.

## Remarks

The source's claims beyond the statement above.

- De Bortoli conjectures that additional assumptions on $\mathcal M$ improve the dependence on $1/\varepsilon$ from exponential to polynomial, and his Theorem 3 assumes a Hessian bound to obtain it (not read; unverified).

## Related topics

- [Girsanov KL error bound for continuous reverse-time diffusion](reverse-ou-kl-bound.md): the continuous-time comparison with a full-horizon reverse SDE and a Lipschitz score field, which this result does not reduce to directly.

## Sources

- V. De Bortoli, *Convergence of denoising diffusion models under the manifold hypothesis*, Transactions on Machine Learning Research (2022), Theorem 1 and equation (5), Sections 2 and 3, <https://openreview.net/forum?id=MhK5aXo3gB> (not read; unverified), for the statement and the recursion.
