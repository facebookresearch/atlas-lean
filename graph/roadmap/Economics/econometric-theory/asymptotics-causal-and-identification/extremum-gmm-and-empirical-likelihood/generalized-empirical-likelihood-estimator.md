# Generalized empirical likelihood (GEL) estimator

Generalized empirical likelihood estimates parameters defined by unconditional moment restrictions through a saddle-point problem indexed by a concave carrier function. Empirical likelihood, exponential tilting and the continuous-updating GMM estimator are its leading members.

**Setting.** Let $Z_1,\dots,Z_n$ be i.i.d., let $\Theta\subseteq\mathbb R^p$, and let $g:\mathcal Z\times\Theta\to\mathbb R^m$ with $m\ge p$ satisfy the moment restriction $E[g(Z,\theta_0)]=0$. Write $g_i(\theta)=g(Z_i,\theta)$. Let $\mathcal V\subseteq\mathbb R$ be an open interval containing $0$ and let $\rho:\mathcal V\to\mathbb R$ be strictly concave and twice continuously differentiable, normalized so that $\rho'(0)=\rho''(0)=-1$. For $\theta\in\Theta$ put $\hat\Lambda_n(\theta)=\{\lambda\in\mathbb R^m:\lambda'g_i(\theta)\in\mathcal V\text{ for }i=1,\dots,n\}$.

**Definition (GEL estimator).** The GEL criterion and estimator are

$$
\hat P_n(\theta,\lambda)=\frac1n\sum_{i=1}^n\bigl[\rho(\lambda'g_i(\theta))-\rho(0)\bigr],\qquad \hat\theta_{\mathrm{GEL}}\in\arg\min_{\theta\in\Theta}\ \sup_{\lambda\in\hat\Lambda_n(\theta)}\hat P_n(\theta,\lambda),
$$

When the outer minimum and the corresponding inner supremum are attained, write $\hat\lambda$ for an inner maximizer at $\hat\theta_{\mathrm{GEL}}$. Provided the denominator is nonzero, the implied weights are $\hat\pi_i=\rho'(\hat\lambda'g_i)/\sum_{j=1}^n\rho'(\hat\lambda'g_j)$ with $g_i=g_i(\hat\theta_{\mathrm{GEL}})$. These are positive probabilities for empirical likelihood and exponential tilting; for continuous updating they can be signed.

**Members.**

- Empirical likelihood: $\rho(v)=\log(1-v)$ on $\mathcal V=(-\infty,1)$.
- Exponential tilting: $\rho(v)=-e^{v}$ on $\mathcal V=\mathbb R$.
- Continuous-updating GMM: $\rho(v)=-v-v^2/2$ on $\mathcal V=\mathbb R$; the profiled criterion equals one half of the continuous-updating GMM objective.

**Conventions.** The normalization $\rho'(0)=\rho''(0)=-1$ fixes the scale of $\lambda$; the third derivative $\rho_3=\rho'''(0)$ distinguishes members at higher order ($\rho_3=-2$ for empirical likelihood, $-1$ for exponential tilting, $0$ for continuous updating).

## Depends on

- [Extremum estimator and its population criterion](extremum-estimator.md)
- [Generalized method of moments model and estimator](../../gmm-and-moment-conditions/gmm-moment-model-and-estimator.md)

## Proof depends on

None.

## Sources

- R. J. Smith (1997). [Alternative Semi‐parametric Likelihood Approaches to Generalised Method of Moments Estimation](https://doi.org/10.1111/j.0013-0133.1997.174.x). *The Economic Journal* 107, 503-519.
- W. K. Newey, R. J. Smith (2004). [Higher Order Properties of Gmm and Generalized Empirical Likelihood Estimators](https://doi.org/10.1111/j.1468-0262.2004.00482.x). *Econometrica* 72, 219-255.
