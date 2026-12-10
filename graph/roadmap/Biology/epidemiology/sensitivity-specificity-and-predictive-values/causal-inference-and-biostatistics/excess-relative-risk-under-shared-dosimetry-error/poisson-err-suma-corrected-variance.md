# SUMA-corrected variance for the Poisson excess relative risk model

Let the follow-up times $t_i$ and the fitted hazards $h_i(z)$ at the Monte Carlo mean doses $z$
be positive, the count means $t_i h_i(x)$ be nonnegative at every dose vector $x(\omega)$, the
doses be measurable and square-integrable and satisfy the SUMA and Berkson relations under $P$,
and the fitted Fisher information $I$ be nonsingular, and let the map from doses to count laws
be measurable, with $\mu_i = t_i h_i(z)$, $Q$ the matrix of
log-rate derivatives and $G$ the dose sensitivity. Then:

* at every dose vector $v$ with $t_i h_i(v) \ge 0$ for all $i$, the independent Poisson counts
  have the product Poisson likelihood, which equals the piecewise-exponential survival
  likelihood up to the factor $\prod_i y_i! / t_i^{y_i}$;
* $I = Q \operatorname{diag}(\mu) Q^{\mathsf T}$ (the source's S1 File);
* under the count law averaged over the dose errors, the score has covariance
  $I + b_1^2 M \operatorname{Cov}(X_1 \mid Z_1) M^{\mathsf T}$ with $M = Q G$, and the first-order
  estimator $\theta + I^{-1} S$ has covariance
  $I^{-1} + b_1^2 I^{-1} M \operatorname{Cov}(X_1 \mid Z_1) M^{\mathsf T} I^{-1}$;
* any score-solving fit through the mean counts, differentiable there, differs from
  $\theta + I^{-1} S$ by $o(\lVert y - \mu \rVert)$;
* the derivative of $t_i h_i$ in the first dose $x_i$ at $z$ is $b_1 G_{ii}$, and $G$ is the
  source's background-only matrix $\operatorname{diag}(t_i r_i)$, with background rates
  $r_i = e^{a_0 + a_1 C_{1,i} + a_2 C_{2,i} + a_3 C_{3,i}}$, when every modifier exponent
  $a_4 A_{1,i} + a_5 A_{2,i}$ is zero.

The source prints $G$ without the factor $e^{a_4 A_{1,i} + a_5 A_{2,i}}$. Its
approximation $\hat\theta - \theta \approx I^{-1} S$ is read here as the first-order expansion
above; no exact covariance identity for the nonlinear fit is asserted.

## Sources

- Z. Zhang et al., "Correction of confidence intervals in excess relative risk models using Monte Carlo dosimetry systems with shared errors", PLoS ONE 12(4) (2017), e0174641, Data and methods, Eq (1), the SUMA model and Eq (2), and S1 File, https://doi.org/10.1371/journal.pone.0174641.
