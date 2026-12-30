# Minimax upper bound under covariate shift

How much can training data from one population tell us about regression in another? Consider the
covariate shifts of Pathak, Ma and Wainwright in the regime $0 < \alpha < 1$ of §2.4. The covariate
law changes, but the conditional response law does not. The guarantee concerns this family, not
unrestricted shifts or causal interventions.

Let $C \ge 1$, $0 < \beta \le 1$ and $\sigma \ge L > 0$. For Borel probability laws $P,Q$ on
$[0,1]$, write $\rho_h(P,Q)$ for the mean under $Q$ of the reciprocal $P$-mass of the closed
radius-$h$ ball about the test point. Require $(P,Q) \in \mathcal D'(\alpha,C)$, that is,

$$
h^\alpha \rho_h(P,Q) \le C \quad\text{and}\quad \rho_h(Q,Q) \le C
\qquad (0<h\le 1).
$$

Let $n_P,n_Q$ be nonnegative integers. Take independent labelled observations, $n_P$ with
covariate law $P$ and $n_Q$ with law $Q$. Either sample may be empty. Given $x$, the real response
has mean $f(x)$ and variance at most $\sigma^2$. Let $\mathcal F(\beta,L)$ consist of real functions
on $[0,1]$ vanishing at zero
with $|f(x)-f(y)|\le L|x-y|^\beta$ for all $x,y$. Estimate $f$ from the observations and measure
squared error against $f$ on a fresh target covariate, not against a noisy response.

There are a constant $c'_u>0$ independent of $n_P,n_Q,n_P+n_Q,\sigma^2$ and a positive integer
$n_u(\sigma,\beta,L,\alpha,C)$ such that if $\max\{n_P,n_Q\}\ge n_u$, then for every such pair
$(P,Q)$ the minimax target risk satisfies

$$
\inf_{\widehat f}\;\sup_{f\in\mathcal F(\beta,L)}
\mathbb E_f\!\left[\int_{[0,1]} (\widehat f(x)-f(x))^2\,dQ(x)\right]
\le c'_u\left[\left(\frac{n_P}{\sigma^2}\right)^{\frac{2\beta}{2\beta+\alpha}}
+\frac{n_Q}{\sigma^2}\right]^{-1}.
$$

The infimum ranges over measurable estimators $\widehat f$ based on the labelled observations.
The expectation averages over their training sample. The [matching lower bound](lower-bound.md)
holds for a particular admissible pair; it does not require every pair to be that difficult.

## Depends on

- [Integrated inverse ball mass](ball-similarity.md)
- [Covariate shifts with bounded target similarity](shift-family.md)
- [Anchored Hölder class](anchored-holder-class.md)
- [Target regression risk](target-risk.md)
- [Minimax target risk for a fixed pair](minimax-risk.md)

## Proof depends on

- [Local averaging with a uniform kernel](local-average.md)
- [Target risk bound for local averaging](smoothing-risk.md)

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §§1 and 2.1–2.4, (4b), Corollary 1(b), (5b), and Appendix A.3; comparison after Theorem 2, (7b). The range here is the subunit exponent case discussed in §2.4.
