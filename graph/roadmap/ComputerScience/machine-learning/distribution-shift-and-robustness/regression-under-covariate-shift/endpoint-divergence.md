# Relative entropy bound for the endpoint alternatives

Fix $0<\alpha,\beta\le 1$, $L>0$, $\sigma>0$ and nonnegative integers $n_P,n_Q$ with
$n_P+n_Q\ge 1$. The independent covariates on $[0,1]$ have source density
$\alpha(1-x)^{\alpha-1}$ for the first $n_P$ observations and target law $\delta_1$ for the
other $n_Q$. Under regression function $f$, let $\mu_f$ be the joint observation law with
responses $f(X_i)+\xi_i$, where the $\xi_i$ are independent $\mathcal N(0,\sigma^2)$ variables
independent of the covariates.

Take sample sizes large enough that the following choice gives $t\in[0,1]$:

$$
1-t=\left[
\left(\frac{L^2 n_P}{2\sigma^2}\right)^{1/(2\beta+\alpha)}
+\left(\frac{L^2 n_Q}{2\sigma^2}\right)^{1/(2\beta)}
\right]^{-1}.
$$

For $f_t(x)=L(\max\{x-t,0\})^\beta$ and $g(x)=0$, the relative entropy in nats obeys

$$
D(\mu_{f_t}\,\|\,\mu_g)\le 2.
$$

## Depends on

- [Endpoint experiment for covariate shift](endpoint-experiment.md)
- [Target regression risk](target-risk.md)
- [Gaussian distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Relative entropy as an integral of kernel divergences](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div-comp-prod-eq-lintegral.md) for the common law of the covariate vector.
- [Multivariate normal distribution](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/multivariate-gaussian.md)
- [KL divergence between Gaussians with equal covariance](../../../../InformationTheory/information-inequalities/gaussian-channels-and-kl-divergence/vector-gaussian-kl-divergence/kl-div-multivariate-gaussian-same-covari.md) for the conditional laws of the response vector.
- [Additivity of the nonnegative integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/lintegral-add-left.md)
- [Squared norms of the endpoint alternative](alternative-norms.md)

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §4.2, PDF p. 8, bottom left (Gaussian model and squared-norm identity for the packing in that section), and Appendix A.6, PDF pp. 13–14 (endpoint alternatives, choice of $t$ and final bound $D\le 2$).
