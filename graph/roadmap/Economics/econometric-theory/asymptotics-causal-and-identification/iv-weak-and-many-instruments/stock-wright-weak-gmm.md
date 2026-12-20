# Stock-Wright GMM with weak identification

When moment conditions identify part of the parameter only weakly, GMM estimators of the weakly identified components are inconsistent with non-normal limits, but the continuous-updating objective at the true parameter remains chi-square and yields identification-robust confidence sets.

**Setting.** Let $\phi_t(\theta)\in\mathbb R^m$, $t=1,\dots,n$, be moment functions with $\theta=(\alpha',\beta')'\in\Theta$ compact and $\bar\phi(\theta)=n^{-1}\sum_t\phi_t(\theta)$. Weak identification of $\beta$ is modeled by

$$
E[\bar\phi(\theta)]=n^{-1/2}m_{1n}(\theta)+m_2(\alpha),
$$

with $m_{1n}\to m_1$ uniformly, $m_2(\alpha)=0$ only at $\alpha_0$, and $\partial m_2/\partial\alpha'$ of full column rank at $\alpha_0$. Assume $\Psi_n(\theta)=\sqrt n(\bar\phi(\theta)-E\bar\phi(\theta))$ converges weakly to a mean-zero Gaussian process $\Psi(\theta)$ with covariance $\Omega(\theta,\theta)$ positive definite, and $\hat\Omega(\theta)\xrightarrow{p}\Omega(\theta,\theta)$ uniformly. The continuous-updating objective is $S_n(\theta)=n\,\bar\phi(\theta)'\hat\Omega(\theta)^{-1}\bar\phi(\theta)$.

**Theorem (Stock and Wright 2000).** The continuous-updating and two-step GMM estimators satisfy $\hat\alpha\xrightarrow{p}\alpha_0$, while, under Stock and Wright's uniform local expansion and almost-sure uniqueness conditions for the corresponding concentrated limiting criterion, $\hat\beta$ converges in distribution to its random minimizer. This limit need not equal $\beta_0$, and the corresponding limit of $\sqrt n(\hat\alpha-\alpha_0)$ need not be normal. At the true parameter, regardless of identification strength,

$$
S_n(\theta_0)\xrightarrow{d}\chi^2_m ,
$$

so $\{\theta:S_n(\theta)\le\chi^2_{m,1-a}\}$ is a confidence set with asymptotic coverage $1-a$.

## Depends on

- [Generalized method of moments model and estimator](../../gmm-and-moment-conditions/gmm-moment-model-and-estimator.md)

## Proof depends on

None.

## Sources

- J. H. Stock, J. H. Wright (2000). [GMM with Weak Identification](https://doi.org/10.1111/1468-0262.00151). *Econometrica* 68, 1055-1096.
