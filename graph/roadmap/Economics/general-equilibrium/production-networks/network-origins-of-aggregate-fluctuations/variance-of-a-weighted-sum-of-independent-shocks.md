# Variance of a weighted sum of independent shocks

Let $\mu$ be a probability measure, let $\iota$ be a finite index set, and let $\varepsilon_i$, $i \in \iota$, be real random variables in $L^2(\mu)$ that are pairwise independent. Let $a_i \in \mathbb{R}$ for $i \in \iota$.

**Theorem.**

$$\operatorname{Var}\Bigl(\sum_{i \in \iota} a_i \varepsilon_i\Bigr) = \sum_{i \in \iota} a_i^2 \operatorname{Var}(\varepsilon_i).$$

## Sources

- D. Acemoglu, V. M. Carvalho, A. Ozdaglar and A. Tahbaz-Salehi, "The network origins of aggregate fluctuations", *Econometrica* 80(5):1977–2016, 2012, <https://doi.org/10.3982/ECTA9623>: Section 3.1, the formula for aggregate volatility before equation (6), p. 1988, with Assumption 2 (p. 1987). The source states the formula for aggregate output $y_n = \sum_i v_{in}\varepsilon_{in}$, with the influence-vector weights $v_{in}$ and mean-zero sectoral shocks of variances $\sigma_{in}^2$ that are independent across sectors; the statement above, for any real weights and pairwise independent shocks in $L^2$, is derived here.
