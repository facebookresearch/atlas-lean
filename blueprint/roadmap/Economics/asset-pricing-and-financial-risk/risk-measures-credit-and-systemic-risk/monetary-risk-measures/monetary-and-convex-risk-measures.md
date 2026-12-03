# Monetary and convex risk measures

Let $\Omega$ be a set and let $\mathcal{X}$ be a linear space of real-valued functions on $\Omega$ that contains the constant functions; inequalities between elements of $\mathcal{X}$ hold pointwise on $\Omega$. A financial position is an element $X \in \mathcal{X}$, read as its discounted net worth at the end of one period.

A *monetary risk measure* on $\mathcal{X}$ is a map $\rho : \mathcal{X} \to (-\infty, \infty]$ with $\rho(0) < \infty$ that is

- *monotone*: $X \ge Y$ implies $\rho(X) \le \rho(Y)$, for all $X, Y \in \mathcal{X}$;
- *cash-invariant*: $\rho(X + m) = \rho(X) - m$ for all $X \in \mathcal{X}$ and all real $m$.

It is *normalized* if $\rho(0) = 0$. Its *acceptance set* is

$$
\mathcal{A}_\rho = \{ X \in \mathcal{X} : \rho(X) \le 0 \}.
$$

A monetary risk measure is a *convex risk measure* if

$$
\rho(\lambda X + (1 - \lambda) Y) \le \lambda \rho(X) + (1 - \lambda) \rho(Y) \quad \text{for all } X, Y \in \mathcal{X},\ \lambda \in (0, 1),
$$

and a convex risk measure is *coherent* if it is also *positively homogeneous*: $\rho(\lambda X) = \lambda \rho(X)$ for all $X \in \mathcal{X}$ and all $\lambda \ge 0$. For real-valued maps this is the notion of a [coherent risk measure](../../../../Probability/foundations/sublinear-expectations-and-model-uncertainty/coherent-risk-measures/is-coherent-risk-measure.md) under sublinear expectations: a coherent risk measure is normalized, cash-invariant and subadditive, and a monetary risk measure that is subadditive and positively homogeneous is convex. A monetary risk measure is *subadditive* if $\rho(X + Y) \le \rho(X) + \rho(Y)$ for all $X, Y \in \mathcal{X}$.

The number $\rho(X)$ is read as a capital requirement: the least amount of cash that, added to $X$ and held without risk, makes the position acceptable. Monotonicity says that a position paying more in every scenario needs no more capital, and cash invariance says that cash added to the position lowers the requirement by the same amount. Convexity says that diversification does not increase the capital requirement.

## Depends on

- [Coherent risk measure](../../../../Probability/foundations/sublinear-expectations-and-model-uncertainty/coherent-risk-measures/is-coherent-risk-measure.md): the notion a real-valued coherent risk measure coincides with.

## Proof depends on

- [Coherent risk measures of constants](../../../../Probability/foundations/sublinear-expectations-and-model-uncertainty/coherent-risk-measures/map-const.md): cash invariance of a coherent risk measure, from its values on constants.
- Subadditivity and positive homogeneity give convexity in one line: $\rho(\lambda X + (1-\lambda) Y)$ $\le \rho(\lambda X) + \rho((1-\lambda) Y)$ $= \lambda \rho(X) + (1-\lambda)\rho(Y)$.

## Sources

- H. Föllmer and S. Weber, “The axiomatic approach to risk measures for capital determination”, *Annual Review of Financial Economics* 7 (2015), 301–337, <https://doi.org/10.1146/annurev-financial-111914-042031>; authors’ copy of 5 January 2015: <https://www.math.hu-berlin.de/~foellmer/papers/FW_2015_01_05.pdf>, Section 2.1 (Definition 2.1 and the acceptance set (2)) and Section 2.2 (Definition 2.4 and Remark 2.5).
- H. Föllmer and A. Schied, “Convex and coherent risk measures”, survey written for the *Encyclopedia of Quantitative Finance*, authors’ copy of 8 October 2008: <https://www2.mathematik.hu-berlin.de/~foellmer/papers/CCRM.pdf>, Section 2 (Definitions 2.1–2.3).
- H. Föllmer and A. Schied, “Convex measures of risk and trading constraints”, *Finance and Stochastics* 6(4) (2002), 429–447, <https://doi.org/10.1007/s007800200072>: the convex case of the axioms.
