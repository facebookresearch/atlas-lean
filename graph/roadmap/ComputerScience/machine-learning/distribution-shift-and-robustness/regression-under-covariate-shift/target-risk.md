# Target regression risk

Let $P,Q$ be Borel probability laws on $[0,1]$, and $n_P,n_Q$ nonnegative integers with
$n=n_P+n_Q\ge 1$. The observations $(X_i,Y_i)\in[0,1]\times\mathbb R$ are independent pairs.
The first $n_P$ covariates have law $P$ and the other $n_Q$ have law $Q$. At each covariate value
$x$ the same conditional response law is used in both samples. Its mean is $f(x)$ and, for a
noise scale $\sigma>0$, it satisfies

$$
\mathbb E[(Y_i-f(x))^2\mid X_i=x]\le \sigma^2 \qquad (x\in[0,1]).
$$

Fix this model at regression function $f$ and denote the law of all observations by $\mu_f$.
For a measurable estimate $\widehat f$ based on the observations, the **target regression risk** is

$$
R_{P,Q}(\widehat f,f)=
\mathbb E_{\mu_f}\!\left[\int_{[0,1]}(\widehat f(x)-f(x))^2\,dQ(x)\right].
$$

The inner average tests the estimate at a fresh draw from $Q$ even if $n_Q=0$. The outer average
is over the training sample.

## Depends on

- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Regular conditional distribution](../../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Expected risk](../../generalization-bounds-and-concentration/risk.md)

## Proof depends on

None.

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §1 (target loss), §2.1, (2) and Assumptions 2–3, §§2.2–2.3, (3) and (5b), Appendix A.4 (independence of the covariate and noise pairs) and Appendix A.6 (observation law).
