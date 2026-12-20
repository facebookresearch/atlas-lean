# Similarity of the endpoint pair

For $0<\alpha\le 1$, take the source law $P_\alpha$ of density $\alpha(1-x)^{\alpha-1}$ on the
unit interval and the target $Q=\delta_1$. For every $0<h\le 1$ the integrated inverse ball
mass satisfies

$$
\rho_h(P_\alpha,Q)=\frac{1}{P_\alpha(B(1,h))}=h^{-\alpha},
$$

where $B(1,h)=[1-h,1]$. The pair belongs to $\mathcal D'(\alpha,1)$, the family requiring
$h^\alpha\rho_h(P_\alpha,Q)\le 1$ and $\rho_h(Q,Q)\le 1$ at every such radius.

## Depends on

- [Endpoint experiment for covariate shift](endpoint-experiment.md)
- [Integrated inverse ball mass](ball-similarity.md)
- [Covariate shifts with bounded target similarity](shift-family.md)

## Proof depends on

- [Integral against a point mass](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/dirac-point-evaluation.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §2.3, (4b), and Appendix A.6, computation of $\rho_h$ and membership in $\mathcal D'(\alpha,1)$.
