# Squared norms of the endpoint alternative

Let $0<\alpha,\beta\le 1$, $L>0$ and $t\in[0,1]$. Put $f_t(x)=L(\max\{x-t,0\})^\beta$ on
$[0,1]$. Take $P_\alpha$ with Lebesgue density $\alpha(1-x)^{\alpha-1}$ there and $Q=\delta_1$.
The squared norms of the same alternative under these two laws satisfy

$$
\int_{[0,1]} f_t^2\,dQ=L^2(1-t)^{2\beta},\qquad
\int_{[0,1]} f_t^2\,dP_\alpha\le L^2(1-t)^{2\beta+\alpha}.
$$

## Depends on

- [Endpoint experiment for covariate shift](endpoint-experiment.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Integral against a point mass](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/dirac-point-evaluation.md)

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, Appendix A.6, the two norm estimates immediately after Lemma 5.
