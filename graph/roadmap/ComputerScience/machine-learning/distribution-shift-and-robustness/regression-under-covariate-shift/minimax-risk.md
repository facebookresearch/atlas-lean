# Minimax target risk for a fixed pair

Fix source and target covariate laws $P,Q$ on $[0,1]$ and integers $n_P,n_Q\ge 0$ with
$n_P+n_Q\ge 1$. Let $0<\beta\le 1$, $L>0$ and $\sigma>0$. For each $f$ in the anchored Hölder
class $\mathcal F(\beta,L)$, fix the regression experiment with independent observations,
$n_P$ from the source and $n_Q$ from the target, and a common response law given $x$ of mean
$f(x)$ and variance at most $\sigma^2$.

With $R_{P,Q}(\widehat f,f)$ the expected squared error against $f$ integrated under $Q$, the
minimax target risk for this pair and experiment is

$$
M(P,Q)=\inf_{\widehat f}\;\sup_{f\in\mathcal F(\beta,L)}R_{P,Q}(\widehat f,f).
$$

The infimum ranges over measurable estimators based on the labelled sample. The supremum varies
the regression function, not the pair of covariate laws.

## Depends on

- [Anchored Hölder class](anchored-holder-class.md)
- [Target regression risk](target-risk.md)

## Proof depends on

None.

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §§2.1 and 2.3–2.4, left sides of (5b) and (7b), and Appendix A.4 (independence).
