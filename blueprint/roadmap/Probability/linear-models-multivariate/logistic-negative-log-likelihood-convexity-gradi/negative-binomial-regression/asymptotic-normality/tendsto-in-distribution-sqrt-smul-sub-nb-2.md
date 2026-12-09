# Asymptotic normality of negative binomial regression with random design

Consider negative
binomial regression with joint parameter $p = (\beta, \theta)$, coefficients
$\beta \in \mathbb{R}^\kappa$ ($\kappa$ finite) and shape $\theta$: an observation $z = (x, y)$
(covariate row $x$, count $y$) has density $f_p(z) = \mathrm{NB}(y; \theta, e^{x^\top\beta})$, with
closed-form score $s_p(z)$ and observed information $J_p(z)$. Let $z_i = (x_i, y_i)$ be mutually
independent observations on a probability space with covariates of law $\mu_X$ and counts
conditionally $\mathrm{NB}(\theta_0, e^{x_i^\top\beta_0})$, $\theta_0 > 0$ (reference measure
$\mu_X \otimes$ counting measure), and let $I(p_0)$ be the Fisher information. Let
$0 < \delta \le \theta_0$ and let $M$ be a measurable function, integrable under the law of $z_i$,
with $\|J_p(z) - J_{p_0}(z)\| \le M(z)\|p - p_0\|$ for every $z$ and every $p$ within distance
$\delta$ of $p_0$; let $J_{p_0}$ be integrable with mean $I(p_0)$, and let $s_{p_0}$ be
square-integrable with mean $0$, and let $I(p_0)$ be invertible. Let $\hat p_n$ be almost everywhere
measurable and consistent for $p_0$, with $\sum_{i\lt n}s_{\hat p_n}(z_i) = 0$ with probability tending
to one. Then $\sqrt n(\hat p_n - p_0)$ converges in distribution to any almost everywhere measurable
$Z$ with $\langle Z, t\rangle \sim \mathcal N(0, \langle I(p_0)^{-1}t, t\rangle)$.
