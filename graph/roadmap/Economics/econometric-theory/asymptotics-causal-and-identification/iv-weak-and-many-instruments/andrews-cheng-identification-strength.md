# Andrews-Cheng uniform asymptotics across identification strength

When one parameter controls whether another is identified, extremum estimators have distinct limits under weak, semi-strong and strong identification, and confidence sets built from least-favorable or data-driven critical values are uniformly valid across all strengths.

**Setting.** Let $\theta=(\beta,\zeta,\pi)\in\Theta$ and let $\hat\theta_n$ minimize a criterion $Q_n(\theta)$ whose limit does not depend on $\pi$ when $\beta=0$. Consider true values $\theta_n=(\beta_n,\zeta_n,\pi_n)\to(\beta_0,\zeta_0,\pi_0)$ classified as weak identification when $\sqrt n\beta_n\to b\in\mathbb R^{d_\beta}$, semi-strong when $\beta_n\to0$ and $\sqrt n\|\beta_n\|\to\infty$, and strong when $\beta_n\to\beta_0\ne0$. Use the stochastic expansion, identification and inference assumptions in [Andrews and Cheng (2012)](https://doi.org/10.3982/ECTA9456). For the displayed weak limit, expand uniformly over $\pi$ about a common criterion value at $(0,\zeta_n)$ (up to $o_p(n^{-1})$), with gradient process $G_n(\pi)$ converging weakly to a Gaussian process $G(\pi)$, uniformly positive definite Hessian limit $H(\pi)$, drift $K(\pi)b$, and an almost surely unique minimizer of the concentrated limit. The semi-strong and strong claims use the paper's rescaled nonsingular curvature and score-limit conditions; the uniform inference claim additionally uses the conditions for the specified critical-value construction.

**Theorem (Andrews and Cheng 2012).**

- Under weak identification, $\hat\pi_n\xrightarrow{d}\pi^*(b)=\arg\min_\pi\xi(\pi;b)$ with $\xi(\pi;b)=-\tfrac12(G(\pi)+K(\pi)b)'H(\pi)^{-1}(G(\pi)+K(\pi)b)$, so $\hat\pi_n$ is inconsistent, and $\sqrt n(\hat\beta_n-\beta_n,\hat\zeta_n-\zeta_n)$ converges to a functional of the same process evaluated at $\pi^*(b)$.
- Under semi-strong and strong identification, all parameters are asymptotically normal, with $\hat\pi_n-\pi_n$ converging at rate $\sqrt n\|\beta_n\|$.
- Confidence sets that use least-favorable critical values over $(b,\pi_0)$, or identification-category-selection critical values switching on a test of $\beta=0$ with threshold $\kappa_n\to\infty$ and $\kappa_n/\sqrt n\to0$, have asymptotic size equal to the nominal level uniformly over the parameter space.

## Expansion

- Concentrate out $(\beta,\zeta)$ for fixed $\pi$ using the quadratic expansion and obtain the limit criterion $\xi(\pi;b)$ under weak identification.
- Apply the argmax continuous mapping theorem to obtain the limit of $\hat\pi_n$.
- Rescale $\pi$ by $\|\beta_n\|$ under semi-strong identification to recover asymptotic normality.
- Combine the limits across all drifting sequences, using a subsequence argument, to show uniform validity of the robust critical values.

## Depends on

- [Extremum estimator and its population criterion](../extremum-gmm-and-empirical-likelihood/extremum-estimator.md)

## Proof depends on

- [Asymptotic normality of smooth extremum estimators](../extremum-gmm-and-empirical-likelihood/extremum-estimator-asymptotic-normality.md)

## Sources

- D. W. K. Andrews, X. Cheng (2010). [Estimation and Inference with Weak, Semi-Strong, and Strong Identification](https://doi.org/10.2139/ssrn.1688963). Working-paper version.
