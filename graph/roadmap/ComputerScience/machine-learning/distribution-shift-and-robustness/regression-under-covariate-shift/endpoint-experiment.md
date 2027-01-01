# Endpoint experiment for covariate shift

Fix $0<\alpha\le 1$. On $[0,1]$ let the source $P_\alpha$ have Lebesgue density
$p_\alpha(x)=\alpha(1-x)^{\alpha-1}$ for $0\le x<1$, and take the target $Q=\delta_1$, the unit
point mass at $1$. The value of the density at $1$ is immaterial.

For $L>0$, $0<\beta\le 1$ and $t\in[0,1]$, the two regression functions compared in this
experiment are $g(x)=0$ and

$$
f_t(x)=L\big(\max\{x-t,0\}\big)^\beta \qquad (0\le x\le 1).
$$

## Depends on

- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

None.

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, Appendix A.6, construction of the distributions and the two alternatives preceding Lemma 5, for Theorem 2(b), (7b).
