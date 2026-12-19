# Newey-Smith higher-order bias of GMM and GEL

To order one over n, generalized empirical likelihood avoids the bias that two-step GMM incurs from correlation between moments and their Jacobian; empirical likelihood also removes the third-moment term, and bias-corrected empirical likelihood is higher-order efficient.

**Setting.** Under the GEL first-order conditions, assume additionally that $g$ is four times continuously differentiable near $\theta_0$ with dominated derivatives and sufficient moments. Let $\Sigma=(G'\Omega^{-1}G)^{-1}$, $H=\Sigma G'\Omega^{-1}$, $P=\Omega^{-1}-\Omega^{-1}G\Sigma G'\Omega^{-1}$, $g_i=g(Z_i,\theta_0)$ and $G_i=\partial g(Z_i,\theta_0)/\partial\theta'$. Let $a\in\mathbb R^m$ have entries $a_j=\tfrac12\operatorname{tr}(\Sigma E[\partial^2g_{ij}/\partial\theta\partial\theta'])$, where $g_{ij}$ is the $j$-th entry of $g_i$, and let $\rho_3=\rho'''(0)$.

**Theorem (Newey and Smith 2004).** The $O(n^{-1})$ biases of the stochastic expansions are

$$
\mathrm{Bias}(\hat\theta_{\mathrm{GMM}})=B_I+B_G+B_\Omega+B_W,\qquad \mathrm{Bias}(\hat\theta_{\mathrm{GEL}})=B_I+\Bigl(1+\frac{\rho_3}{2}\Bigr)B_\Omega,
$$

where $B_I=n^{-1}H(-a+E[G_iHg_i])$ is the bias of the infeasible estimator based on the optimal linear combination $G'\Omega^{-1}g$ with known $G$ and $\Omega$, $B_G=-n^{-1}\Sigma E[G_i'Pg_i]$ comes from correlation between moments and their Jacobian, $B_\Omega=n^{-1}HE[g_ig_i'Pg_i]$ comes from third moments, and $B_W$ depends on the preliminary estimator used to form the weighting matrix. For empirical likelihood $\rho_3=-2$, so its bias is $B_I$. After bias correction, empirical likelihood has the smallest higher-order variance among bias-corrected GEL and two-step GMM estimators.

## Expansion

- Expand the GEL first-order conditions in $(\theta,\lambda)$ around $(\theta_0,0)$ to second order and solve for the $O_p(n^{-1})$ term.
- Take expectations term by term, isolating the contributions of $E[G_i'Pg_i]$ and $E[g_ig_i'Pg_i]$ and their dependence on $\rho_3$.
- Repeat the expansion for two-step GMM, where the estimated Jacobian and weighting matrix generate $B_G$ and $B_W$.
- Compare the $O(n^{-2})$ mean-squared errors of the bias-corrected estimators to obtain higher-order efficiency of empirical likelihood.

## Depends on

- [Generalized empirical likelihood (GEL) estimator](generalized-empirical-likelihood-estimator.md)

## Proof depends on

- [First-order equivalence of GEL estimators with efficient GMM](gel-first-order-equivalence.md)

## Sources

- W. K. Newey, R. J. Smith (2004). [Higher Order Properties of Gmm and Generalized Empirical Likelihood Estimators](https://doi.org/10.1111/j.1468-0262.2004.00482.x). *Econometrica* 72, 219-255.
