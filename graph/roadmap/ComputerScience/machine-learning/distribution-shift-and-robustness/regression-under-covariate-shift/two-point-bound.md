# Two-point risk bound at the target endpoint

Let $0<\alpha,\beta\le 1$, $L>0$ and $\sigma>0$. On $[0,1]$ take the source $P_\alpha$ of density
$\alpha(1-x)^{\alpha-1}$ and the target $Q=\delta_1$. Observe independent covariates, $n_P$ from
$P_\alpha$ and $n_Q$ from $Q$, with $n_P,n_Q$ nonnegative integers and $n_P+n_Q\ge 1$. Given a
regression function $f\in\mathcal F(\beta,L)$, each response is $f(X_i)$ plus an independent
$\mathcal N(0,\sigma^2)$ noise, independent also of the covariates. Write $\mu_f$ for the joint
law of the labelled observations.

For $t\in[0,1]$ put $f_t(x)=L(\max\{x-t,0\})^\beta$ and $g(x)=0$. The minimax expected squared
error on $Q$ over the anchored Hölder class satisfies

$$
M(P_\alpha,Q)\ge \frac{L^2(1-t)^{2\beta}}{16}
\exp\!\big(-D(\mu_{f_t}\,\|\,\mu_g)\big),
$$

where $D$ is relative entropy in nats.

## Depends on

- [Endpoint experiment for covariate shift](endpoint-experiment.md)
- [Anchored Hölder class](anchored-holder-class.md)
- [Target regression risk](target-risk.md)
- [Minimax target risk for a fixed pair](minimax-risk.md)
- [Gaussian distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)

## Proof depends on

- [Hölder regularity of the endpoint alternative](holder-alternative.md)
- [Squared norms of the endpoint alternative](alternative-norms.md)
- [Bretagnolle–Huber inequality](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/bretagnolle-huber-inequality.md)

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §§2.1 and 2.3–2.4, §4.2 (Gaussian noise for the lower bound), and Appendix A.6, first display in the application of Le Cam's method.
