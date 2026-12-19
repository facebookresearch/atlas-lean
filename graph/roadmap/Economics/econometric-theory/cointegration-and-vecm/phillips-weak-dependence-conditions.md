# Phillips's weak-dependence conditions on innovations

Let $(\Omega, \mathcal F, P)$ be a probability space, let $n \ge 1$, and let $(\xi_t)_{t \ge 1}$ be a sequence of random vectors in $\mathbb{R}^n$ with components $\xi_{it}$ ($i = 1, \dots, n$) and partial sums $S_t = \sum_{j=1}^{t} \xi_j$, with $S_0 = 0$.

For two $\sigma$-fields $\mathcal A, \mathcal B \subseteq \mathcal F$, the strong mixing measure of dependence is

$$
\alpha(\mathcal A, \mathcal B) = \sup \{ |P(A \cap B) - P(A) P(B)| : A \in \mathcal A,\ B \in \mathcal B \}.
$$

The strong mixing coefficients of $(\xi_t)$ are, for $m \ge 1$,

$$
\alpha_m = \sup_{j \ge 1} \alpha\bigl(\sigma(\xi_1, \dots, \xi_j),\ \sigma(\xi_{j+m}, \xi_{j+m+1}, \dots)\bigr),
$$

and $(\xi_t)$ is **strong mixing** (or $\alpha$-mixing) if $\alpha_m \to 0$ as $m \to \infty$. Bradley states these definitions for sequences of real random variables indexed by $\mathbb{Z}$; their use for random vectors indexed by $t \ge 1$ is this page's convention, the setting in which Phillips uses them.

The sequence $(\xi_t)$ satisfies **Phillips's Assumption 1** if:

- (a) $\mathbb{E}(\xi_t) = 0$ for every $t \ge 1$;
- (b) $\sup_{i, t} \mathbb{E} |\xi_{it}|^{\beta + \varepsilon} < \infty$ for some $\beta > 2$ and some $\varepsilon > 0$;
- (c) the **long-run covariance matrix** $\Sigma = \lim_{T \to \infty} T^{-1} \mathbb{E}(S_T S_T^\top)$ exists and is positive definite;
- (d) $(\xi_t)$ is strong mixing, with coefficients satisfying $\sum_{m=1}^{\infty} \alpha_m^{1 - 2/\beta} < \infty$ for the $\beta$ of (b).

## Remarks

The source's claims beyond the statement above. Phillips notes that the conditions allow weakly dependent and heterogeneously distributed innovations, so that the integrated processes they generate include ARIMA$(p, 1, q)$ models under general conditions on the errors; that the summability condition (d) holds when $\alpha_m = O(m^{-\lambda})$ for some $\lambda > \beta / (\beta - 2)$; and that for a weakly stationary sequence $\Sigma$ is a series of autocovariance matrices whose convergence follows from (d) (Section 2, pp. 313–314, equation (3)). Bradley notes that the strong mixing condition was introduced by Rosenblatt (Section 2.1, p. 111).

## Depends on

None.

## Proof depends on

None.

## Sources

- P. C. B. Phillips, "Understanding spurious regressions in econometrics", *Journal of Econometrics* 33:311–340, 1986, [doi:10.1016/0304-4076(86)90001-1](https://doi.org/10.1016/0304-4076(86)90001-1), Section 2, Assumption 1 and equation (3), pp. 313–314; author's copy: http://korora.econ.yale.edu/phillips/pubs/art/a044.pdf.
- R. C. Bradley, "Basic properties of strong mixing conditions. A survey and some open questions", *Probability Surveys* 2:107–144, 2005, [doi:10.1214/154957805100000104](https://doi.org/10.1214/154957805100000104), Section 1.1, equation (1.1), p. 108, and Section 2.1, equations (2.1) and (2.2) and the definition of strong mixing, pp. 110–111.
- M. Rosenblatt, "A central limit theorem and a strong mixing condition", *Proceedings of the National Academy of Sciences of the United States of America* 42:43–47, 1956, the strong mixing condition (not read; unverified).
