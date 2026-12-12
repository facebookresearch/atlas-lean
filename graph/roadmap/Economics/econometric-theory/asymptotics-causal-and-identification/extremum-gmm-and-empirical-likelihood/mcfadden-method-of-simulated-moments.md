# McFadden method of simulated moments

Replacing choice probabilities in discrete-response moment conditions by unbiased simulators with a fixed number of draws per observation keeps the estimator consistent and root-n normal; for frequency simulators the variance is inflated by exactly the factor one plus one over the number of draws.

**Setting.** Observations $(d_i,x_i)$ are i.i.d., with $d_i\in\{0,1\}^J$ indicating the chosen alternative and $P(x,\theta)\in\mathbb R^J$ the choice probabilities, $\theta\in\Theta\subseteq\mathbb R^p$. Instruments $w(x)\in\mathbb R^{J\times q}$, $q\ge p$, satisfy $E[w(x_i)'(d_i-P(x_i,\theta_0))]=0$. For each $i$ draw $\varepsilon_{i1},\dots,\varepsilon_{iR}$ i.i.d., independent of the data and across $i$, held fixed as $\theta$ varies, and let $\tilde P_R(x_i,\theta)=R^{-1}\sum_{r=1}^R\tilde p(x_i,\varepsilon_{ir},\theta)$ with $E[\tilde p(x,\varepsilon,\theta)\mid x]=P(x,\theta)$. The MSM estimator minimizes $\hat m(\theta)'\hat W\hat m(\theta)$ with $\hat m(\theta)=n^{-1}\sum_iw(x_i)'(d_i-\tilde P_R(x_i,\theta))$ and $\hat W\xrightarrow{p}W$ positive definite.

**Theorem (McFadden 1989).** Assume $\Theta$ is compact, $\theta_0$ is interior, the continuous population moment $m(\theta)=E[w(X)'(D-P(X,\theta))]$ has unique zero $\theta_0$, and $\hat m$ converges to $m$ uniformly in probability. Assume $m$ is differentiable at $\theta_0$ with full column rank, the simulated moment at $\theta_0$ has finite second moment, and the centered sample moment satisfies the Pakes–Pollard local stochastic equicontinuity condition. A minimizer, or an approximate minimizer within $o_p(n^{-1})$ in squared weighted criterion value, is then consistent and asymptotically normal for fixed $R$. For the frequency simulator ($\tilde p$ the indicator of the simulated choice),

$$
\sqrt n(\hat\theta_R-\theta_0)\xrightarrow{d}N\Bigl(0,\bigl(1+\tfrac1R\bigr)\Omega_\infty\Bigr),
$$

where $\Omega_\infty=(\Gamma'W\Gamma)^{-1}\Gamma'W\Sigma W\Gamma(\Gamma'W\Gamma)^{-1}$ is the variance of the exact method of moments estimator with the same instruments and weights, $\Gamma=-E[w(x)'\nabla_\theta P(x,\theta_0)]$ has full column rank and $\Sigma=E[w(x)'(\operatorname{diag}P-PP')w(x)]$ at $\theta_0$.

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)

## Proof depends on

- [Pakes-Pollard asymptotics of optimization estimators with nonsmooth criteria](pakes-pollard-nonsmooth-optimization.md)

## Sources

- D. McFadden (1989). [A Method of Simulated Moments for Estimation of Discrete Response Models Without Numerical Integration](https://doi.org/10.2307/1913621). *Econometrica* 57, 995.
