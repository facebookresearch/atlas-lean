# Target risk bound for local averaging

Let $P,Q$ be Borel probability laws on $[0,1]$ and $n_P,n_Q$ nonnegative integers with
$n=n_P+n_Q\ge 1$. Observe independent pairs, the first $n_P$ with covariate law $P$ and the
remaining $n_Q$ with law $Q$. The common conditional response law given $x$ has mean $f(x)$
and variance at most $\sigma^2$ for $\sigma>0$. Take $f$ in the anchored Hölder class
$\mathcal F(\beta,L)$, with $0<\beta\le 1$ and $L>0$.

Set $\mu_n=(n_P P+n_Q Q)/n$ and $\|f\|_\infty=\sup_{x\in[0,1]}|f(x)|$. There is a numerical
constant $c_u>0$ such that for every bandwidth $h>0$, the uniform-kernel local average
$\widehat f_h$ has target risk bounded by

$$
R_{P,Q}(\widehat f_h,f)\le c_u\left(
L^2 h^{2\beta}+\frac{\|f\|_\infty^2+\sigma^2}{n}\rho_h(\mu_n,Q)
\right).
$$

Here $\rho_h(\mu_n,Q)$ averages the reciprocal $\mu_n$-mass of a closed ball over its center
of law $Q$. Interpret the bound in $[0,+\infty]$.

## Depends on

- [Target regression risk](target-risk.md)
- [Anchored Hölder class](anchored-holder-class.md)
- [Local averaging with a uniform kernel](local-average.md)
- [Integrated inverse ball mass](ball-similarity.md)

## Proof depends on

- [Conditional error of the local average](conditional-error.md)
- [Empty neighborhoods and inverse counts](neighborhood-counts.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §§2.1–2.2, Theorem 1, (3), and §4.1, in the anchored unit interval setting of §2.3 and Appendix A.3; Appendix A.4 for independence.
