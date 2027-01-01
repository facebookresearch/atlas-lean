# Multivariate invariance principle for weakly dependent innovations

Let $(\xi_t)_{t \ge 1}$ be a sequence of random vectors in $\mathbb{R}^n$ ($n \ge 1$) satisfying [Phillips's Assumption 1](phillips-weak-dependence-conditions.md), with partial sums $S_t = \sum_{j=1}^{t} \xi_j$, $S_0 = 0$, and positive definite long-run covariance matrix $\Sigma = \lim_{T \to \infty} T^{-1} \mathbb{E}(S_T S_T^\top)$. Let $\Sigma^{1/2}$ be the positive definite square root of $\Sigma$ and $\Sigma^{-1/2}$ its inverse. For $T \ge 1$, define the standardized partial-sum process $Z_T$ on $[0, 1]$ by

$$
Z_T(r) = T^{-1/2} \Sigma^{-1/2} S_{\lfloor T r \rfloor}, \qquad 0 \le r \le 1,
$$

so that $Z_T(r) = T^{-1/2} \Sigma^{-1/2} S_{j-1}$ for $(j-1)/T \le r < j/T$ ($j = 1, \dots, T$) and $Z_T(1) = T^{-1/2} \Sigma^{-1/2} S_T$. Each $Z_T$ is a random element of the product $D[0,1]^n$ of $n$ copies of the [Skorokhod space](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md) $D[0,1]$ of real càdlàg paths on $[0, 1]$, which carries the metric $d_n(f, g) = \max_{1 \le i \le n} d_0(f_i, g_i)$, where $d_0$ is Billingsley's modified Skorokhod metric, the complete metric $d^\circ$ of [D([0,T],E) is Polish for Polish E](../../../Probability/convergence-of-measures/skorokhod-space/d-0-t-e-is-polish-for-polish-e.md) with $T = 1$ and $E = \mathbb{R}$; with $d_n$, $D[0,1]^n$ is a complete separable metric space.

**Theorem (Phillips 1986, Lemma A.1).** As $T \to \infty$, $Z_T$ converges in distribution in $(D[0,1]^n, d_n)$ to $Z$, an $n$-dimensional [standard Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md) started at $0$ and restricted to $[0, 1]$, whose paths lie almost surely in $C[0,1]^n$.

In particular, when $n = 2$ and $\xi_t = (v_t, w_t)^\top$ with independent sequences $(v_t)$ and $(w_t)$, the matrix $\Sigma$ is diagonal with entries $\sigma_v^2 = \lim_{T \to \infty} T^{-1} \mathbb{E}\bigl((\sum_{t=1}^{T} v_t)^2\bigr)$ and $\sigma_w^2 = \lim_{T \to \infty} T^{-1} \mathbb{E}\bigl((\sum_{t=1}^{T} w_t)^2\bigr)$, and the two coordinates of $Z_T$ converge jointly to two independent standard Brownian motions $V$ and $W$.

## Remarks

The source's claims beyond the statement above. Phillips describes the result as a multivariate functional central limit theorem, and notes that univariate results of this kind were obtained by McLeish (1975a) and Herrndorf (1984); for the proof it refers to Phillips (1985c), Theorem 2.2 (Appendix A.1, p. 325).

## Depends on

- [Phillips's weak-dependence conditions on innovations](phillips-weak-dependence-conditions.md)
- [Skorokhod space](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/skorokhod-space.md)
- [D([0,T],E) is Polish for Polish E](../../../Probability/convergence-of-measures/skorokhod-space/d-0-t-e-is-polish-for-polish-e.md)
- [$d$-dimensional Brownian motion](../../../Probability/stochastic-calculus/construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/d-dimensional-brownian-motion.md)

## Proof depends on

- [Univariate invariance principle under strong mixing](univariate-invariance-principle-under-strong-mixing.md)
- [Weak convergence and tightness of the scalar path laws](../../../Probability/infinite-divisibility-regular-variation/levy-processes-and-functional-limits/prokhorov-tightness-bridge-c-and-d.md)
- [Tightness of coordinate laws on a product of Skorokhod spaces](tightness-of-coordinate-laws-on-a-product-of-skorokhod-spaces.md)
- [Skorokhod evaluation maps](../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Continuous mapping theorem](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous.md)
- [Cramér–Wold device](../../../Probability/convergence-of-measures/cramer-wold-theorem/cramer-wold-device.md)
- [Convergence to multivariate Wiener measure](convergence-to-multivariate-wiener-measure.md)

## Expansion

The remaining step is joint finite-dimensional convergence under Assumption 1.

- For each fixed $c\in\mathbb R^n\setminus\{0\}$, verify the scalar hypotheses for $c^\top\xi_t$ with long-run variance $c^\top\Sigma c$. Include the projections giving the coordinates of $Z_T$.
- For $0=r_0<r_1<\cdots<r_k\le 1$, justify asymptotic independence of the vector increments $Z_T(r_j)-Z_T(r_{j-1})$ under the stated mixing condition. The Cramér–Wold test for the joint law allows a different vector of coefficients on each interval. Phillips and Durlauf invoke asymptotic independence in Appendix §2, p. 488, but their Theorem 2.1 also assumes a covariance limit for shifted blocks (p. 475, condition (e)). The missing step must use Assumption 1 without adding that hypothesis.

## Related topics

- [Donsker's invariance principle in the Skorokhod space D([0,1])](../../../Probability/central-limit-theorems/martingale-functional-clt-in-the-skorokhod-space/tendsto-in-distribution-skorokhod-step-p.md), for independent, identically distributed steps
- [Functional CLT for martingale difference arrays in D([0,1])](../../../Probability/central-limit-theorems/aldous-s-tightness-criterion-and-the-functional/tendsto-in-distribution-array-step-proce.md)

## Sources

- P. C. B. Phillips, "Understanding spurious regressions in econometrics", *Journal of Econometrics* 33:311–340, 1986, [doi:10.1016/0304-4076(86)90001-1](https://doi.org/10.1016/0304-4076(86)90001-1), Appendix A.1, the definition of $Z_T$ and of the metric $d_n$, Lemma A.1 and the paragraphs after it, pp. 324–325; author's copy: http://korora.econ.yale.edu/phillips/pubs/art/a044.pdf.
- P. C. B. Phillips, "Asymptotic expansions for non-stationary vector autoregressions", *Econometric Theory* 3:45–68, 1987 (published version of Cowles Foundation Discussion Paper No. 765, Yale University, 1985, whose Theorem 2.2 the source cites for Lemma A.1) (not read; unverified).
- P. C. B. Phillips, [*Asymptotic Expansions in Nonstationary Vector Autoregressions*](http://korora.econ.yale.edu/phillips/pubs/art/a048.pdf), *Econometric Theory* 3 (1987), 45–68, equations (1)–(4), p. 47, Theorem 2.2, p. 49, and Mathematical Appendix, proofs of Theorems 2.1 and 2.2, p. 64. The theorem states the limit for the unstandardized process $X_T$, with Brownian covariance $\Sigma$; the proof uses the standardized process $X_T^*=\Sigma^{-1/2}X_T$. The moment in Theorem 2.2(a) has exponent $\beta$, whereas Assumption 1(b) above uses $\beta+\varepsilon$.
- P. C. B. Phillips and S. N. Durlauf, [*Multiple Time Series Regression with Integrated Processes*](http://korora.econ.yale.edu/phillips/pubs/art/a043.pdf), *Review of Economic Studies* 53 (1986), 473–495, Theorem 2.1, pp. 475–476, and Appendix §§2–4, pp. 487–489, especially the projections and increment argument preceding Lemma A.2 and the marginal tightness criterion in Lemma A.3.
- N. Herrndorf, "A functional central limit theorem for weakly dependent sequences of random variables", *Annals of Probability* 12:141–153, 1984 (not read; unverified).
- D. L. McLeish, "Invariance principles for dependent variables", *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 32:165–178, 1975 (not read; unverified).
