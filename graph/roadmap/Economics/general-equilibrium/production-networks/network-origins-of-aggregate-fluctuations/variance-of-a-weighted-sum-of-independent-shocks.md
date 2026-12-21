# Variance of a weighted sum of independent shocks

Let $\mu$ be a probability measure, let $\iota$ be a finite index set, and let $\varepsilon_i$, $i \in \iota$, be real random variables in $L^2(\mu)$ that are pairwise independent. Let $a_i \in \mathbb{R}$ for $i \in \iota$.

**Theorem.**

$$\operatorname{Var}\Bigl(\sum_{i \in \iota} a_i \varepsilon_i\Bigr) = \sum_{i \in \iota} a_i^2 \operatorname{Var}(\varepsilon_i).$$

**Proof.** Write $X_i = a_i \varepsilon_i$. Each $X_i$ is in $L^2(\mu)$, so by the [variance of a finite sum](../../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md),

$$\operatorname{Var}\Bigl(\sum_i X_i\Bigr) = \sum_i \sum_j \operatorname{cov}(X_i, X_j).$$

The terms split into two kinds.

- *Diagonal terms.*

    $$\operatorname{cov}(X_i, X_i) = \operatorname{Var}(a_i \varepsilon_i) = a_i^2 \operatorname{Var}(\varepsilon_i),$$

    by the [variance of an affine image](../../../../Probability/statistical-estimation/item-response-and-measurement-models/item-response-models/scales-of-measurement/variance-const-mul-add-const.md).

- *Off-diagonal terms.* For $i \ne j$, let $m_i = \int \varepsilon_i\, d\mu$, which is finite because $\mu$ is a probability measure and $\varepsilon_i \in L^2$. Let $\varphi(x) = a_i(x - m_i)$ and $\psi(x) = a_j(x - m_j)$; these are continuous, so $\varphi \circ \varepsilon_i$ and $\psi \circ \varepsilon_j$ are almost everywhere strongly measurable. Since $\varepsilon_i$ and $\varepsilon_j$ are independent, [the expectation of a product of independent functions factors](../../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md):

    $$\operatorname{cov}(X_i, X_j) = \int \varphi(\varepsilon_i)\, \psi(\varepsilon_j)\, d\mu = \int \varphi(\varepsilon_i)\, d\mu \cdot \int \psi(\varepsilon_j)\, d\mu = 0,$$

    because $\int \varphi(\varepsilon_i)\, d\mu = a_i (m_i - m_i) = 0$.

Summing the two kinds gives the formula. ∎

In Mathlib, this follows directly from `ProbabilityTheory.IndepFun.variance_sum` and `ProbabilityTheory.variance_const_mul` (`Mathlib.Probability.Moments.Variance`).

## Depends on

None.

## Proof depends on

- [Variance of a finite sum](../../../../Probability/moments/variances-and-covariances/variance-of-a-finite-sum/variance-sum.md)
- [Variance of an affine image](../../../../Probability/statistical-estimation/item-response-and-measurement-models/item-response-models/scales-of-measurement/variance-const-mul-add-const.md)
- [Expectation of a product of independent functions factors](../../../../Probability/laws-of-large-numbers/kolmogorov-s-three-series-theorem/three-series-theorem/integral-mul-of-indep-comp.md)

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 3.1, the formula for aggregate volatility before equation (6), p. 1988.
