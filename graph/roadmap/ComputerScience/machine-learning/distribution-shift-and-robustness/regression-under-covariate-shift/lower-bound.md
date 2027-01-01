# Minimax lower bound under covariate shift

Fix $0<\alpha\le 1$, $C\ge 1$, $0<\beta\le 1$, $L>0$ and $\sigma>0$. Take independent covariates
on $[0,1]$, with $n_P$ drawn from a source law $P$ and $n_Q$ from a target law $Q$. The sample
sizes are nonnegative integers. Use the Gaussian experiment of the lower bound: for regression
function $f$ the responses are $Y_i=f(X_i)+\xi_i$, with independent $\mathcal N(0,\sigma^2)$
noises independent of the covariates.

There are a constant $c_\ell>0$ independent of $n_P,n_Q,n_P+n_Q,\sigma^2$ and a positive integer
$n_\ell(\sigma,L,C,\alpha,\beta)$ such that for all $\max\{n_P,n_Q\}\ge n_\ell$ there exists
$(P,Q)\in\mathcal D'(\alpha,C)$ for which

$$
\inf_{\widehat f}\;\sup_{f\in\mathcal F(\beta,L)} R_{P,Q}(\widehat f,f)
\ge c_\ell\left[\left(\frac{n_P}{\sigma^2}\right)^{\frac{2\beta}{2\beta+\alpha}}
+\frac{n_Q}{\sigma^2}\right]^{-1}.
$$

The infimum is over estimators from the labelled observations. The regression functions vanish
at zero and are Hölder with exponent $\beta$ and constant $L$. The risk averages their squared
estimation error under $Q$ and over the training data. The restriction on the pair is
$h^\alpha\rho_h(P,Q)\le C$ and $\rho_h(Q,Q)\le C$ for all $0<h\le 1$, with $\rho_h$ the
integrated inverse ball mass.

## Depends on

- [Integrated inverse ball mass](ball-similarity.md)
- [Covariate shifts with bounded target similarity](shift-family.md)
- [Anchored Hölder class](anchored-holder-class.md)
- [Target regression risk](target-risk.md)
- [Minimax target risk for a fixed pair](minimax-risk.md)
- [Gaussian distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)

## Proof depends on

- [Endpoint experiment for covariate shift](endpoint-experiment.md)
- [Similarity of the endpoint pair](endpoint-similarity.md)
- [Two-point risk bound at the target endpoint](two-point-bound.md)
- [Relative entropy bound for the endpoint alternatives](endpoint-divergence.md)

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §§2.1 and 2.3–2.4, (4b), Theorem 2(b), (7b), §4.2 (Gaussian noise), and Appendix A.6 (the two-point argument for $\mathcal D'$).
