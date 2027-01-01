# Pearson–Aitken selection formulas under linear homoscedastic regression

Let $X\in\mathbb R^p$ be the traits under selection and $Y\in\mathbb R^q$ the responses. Under the original law $P$ assume finite second moments. Write $\mu_x,\mu_y$ for the means, $V_x,V_y$ for the covariance matrices and $C_{xy}=E_P[(X-\mu_x)(Y-\mu_y)^\top]=C_{yx}^\top$ for the cross-covariance. Assume $V_x$ is invertible and put $B=C_{yx}V_x^{-1}$.

Selection acts on $X$ only: the selected law $Q$ changes its marginal to one with mean $\tilde\mu_x$ and finite covariance $\tilde V_x$, keeping a common conditional probability kernel $K(x,dy)$ for $Y$ given $X=x$. For almost every $x$ under **each** regressor marginal, $K(x,dy)$ has finite second moments, mean $m(x)=\mu_y+B(x-\mu_x)$ and the same constant covariance matrix $\Sigma$. The residual $Y-m(X)$ need not be independent of $X$.

Then $Y$ has finite second moments under $Q$. Its selected mean, the selected cross-covariance and its selected covariance are

$$
\begin{aligned}
\tilde\mu_y &= \mu_y+C_{yx}V_x^{-1}(\tilde\mu_x-\mu_x),\\
\tilde C_{xy} &= \tilde V_x V_x^{-1}C_{xy},\\
\tilde V_y &= V_y-C_{yx}\bigl(V_x^{-1}-V_x^{-1}\tilde V_x V_x^{-1}\bigr)C_{xy}.
\end{aligned}
$$

In regression form, with $\tilde C_{yx}=\tilde C_{xy}^\top$, the same covariance identities are

$$
\Sigma=V_y-B C_{xy},\qquad
\tilde C_{yx}=B\tilde V_x,\qquad
\tilde V_y=\Sigma+B\tilde V_x B^\top.
$$

For the special case of an independent, centered residual and reweighting by a density depending only on $X$, see [Selected means under linear regression selection](../optimal-selection-indices/pearson-aitken-lawley-selection/integral-response-selected.md) and [Selected covariance blocks under linear regression selection](../optimal-selection-indices/pearson-aitken-lawley-selection/covariance-selected.md).

## Depends on

- [Mean Vector](../../../Probability/moments/variances-and-covariances/covariance-matrices/mean-vector.md)
- [Cov Matrix](../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix-2.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Covariance as an integral of centred real variables](../../../Probability/moments/variances-and-covariances/covariance-as-a-centred-product-integral/covariance-as-an-integral-of-centred-real-variab.md)

## Proof depends on

- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Taking out what is known](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Law of total variance given a σ-field](../../../Probability/moments/variances-and-covariances/law-of-total-variance-given-a-sigma-field.md)
- [Dot Product cov Matrix mul Vec](../../../Probability/moments/variances-and-covariances/covariance-matrices/dot-product-cov-matrix-mul-vec.md)
- [Aitken's block identity](../optimal-selection-indices/pearson-aitken-lawley-selection/aitken-block-identity.md)

## Expansion

- Formalize the two laws with their common kernel, including the case of selection by a normalized density of $X$. Distinguish the two marginal null sets.
- Establish integrability, the selected mean and the cross-covariance. Separate the use of the affine conditional mean from that of the constant conditional covariance.
- Establish the response covariance under both laws, identify the common residual covariance and recover the inverse-matrix form.
- State correlated responses to selection in quantitative genetics separately.

## Sources

The formulas under the stated common-kernel hypotheses are derived here. The historical references are:

- Original selection formulas: [K. Pearson, *Mathematical contributions to the theory of evolution. XI. On the influence of natural selection on the variability and correlation of organs*, Philosophical Transactions of the Royal Society of London A 200 (1903), pp. 1–66][pearson1903influence] (not read; unverified).
- Original selection formulas: [A. C. Aitken, *Note on selection from a multivariate normal population*, Proceedings of the Edinburgh Mathematical Society (2) 4 (1935), pp. 106–110, p. 109, equations (5) and (7)][aitken1935selection] (not read; unverified).
- Extension to linear homoscedastic regression without residual independence: [D. N. Lawley, *A note on Karl Pearson's selection formulae*, Proceedings of the Royal Society of Edinburgh A 62 (1944; also cited as 1943), pp. 28–30][lawley1944note] (not read; unverified).
- [C. V. Dolan, P. C. M. Molenaar and D. I. Boomsma, *Simultaneous genetic analysis of means and covariance structure: Pearson–Lawley selection rules*, Behavior Genetics 24 (1994), pp. 17–24, equations (2a)–(2c)][dolan1994simultaneous] (not read; unverified).

[pearson1903influence]: https://doi.org/10.1098/rsta.1903.0001
[aitken1935selection]: https://doi.org/10.1017/S0013091500008063
[lawley1944note]: https://doi.org/10.1017/S0080454100006385
[dolan1994simultaneous]: https://pubmed.ncbi.nlm.nih.gov/?term=%22Simultaneous+genetic+analysis+of+means+and+covariance+structure%22%5BTitle%5D+AND+Dolan%5BAuthor%5D+AND+1994%5BDate+-+Publication%5D
