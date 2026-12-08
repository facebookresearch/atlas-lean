# Asymptotic normality of the joint negative binomial maximum-likelihood estimate

Consider
negative binomial regression with joint parameter $p = (\beta, \theta)$, coefficients $\beta$ and
shape $\theta$: an observation $z = (x, y)$ (covariate row $x$, count $y$) has density
$f_p(z) = \mathrm{NB}(y; \theta, e^{x^\top\beta})$, with closed-form score $s_p(z)$ and observed
information $J_p(z)$. Let $z_i = (x_i, y_i)$ be mutually independent observations on a probability
space with law $f_{p_0}\,\nu$ for a reference measure $\nu$ and true shape $\theta_0 > 0$, and let
$I(p_0)$ be the Fisher information. Assume, for some $0 < \delta \le \theta_0$:
$\|J_p(z) - J_{p_0}(z)\| \le M(z)\|p - p_0\|$ on $B(p_0, \delta)$ for a measurable integrable $M$;
$s_{p_0}$ is square integrable with mean zero; $J_{p_0}$ is integrable with mean $I(p_0)$; and
$I(p_0)$ is invertible. Let $\hat p_n$ be almost everywhere measurable, consistent for $p_0$, and
solve $\sum_{i\lt n}s_{\hat p_n}(z_i) = 0$ with probability tending to one. Then
$\sqrt n(\hat p_n - p_0)$ converges in distribution to any almost everywhere measurable $Z$ with
$\langle Z, t\rangle \sim \mathcal N(0, \langle I(p_0)^{-1}t, t\rangle)$. For $\nu = \mu_X \otimes$
counting measure this is random-design negative binomial regression; for other $\nu$ the counts need
not be negative binomial. The companion result
`tendstoInDistribution_sqrt_smul_sub_nbJointMLE_randomDesign` states that case.
