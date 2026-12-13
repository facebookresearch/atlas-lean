# Logit choice probabilities from Gumbel shocks

Let $K$ be a finite nonempty set and $v_k \in \mathbb{R}$ for $k \in K$. Let $(\varepsilon_k)_{k \in K}$ be independent random variables, each with the Gumbel distribution of scale $\sigma > 0$, whose cumulative distribution function is

$$F(x) = \exp\bigl(-e^{-x/\sigma}\bigr).$$

**Theorem.** Almost surely, $v_k + \varepsilon_k$ has a unique maximizer $k^\ast \in K$, and for every $k \in K$,

$$\Pr(k^\ast = k) = \frac{e^{v_k/\sigma}}{\sum_{l \in K} e^{v_l/\sigma}}.$$

## Expansion

Statement prerequisites:

- [Gumbel CDF](../../../../Probability/distributions/continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Appendix A, the proof of Lemma 4, which refers to the derivation of these probabilities in Lemma 1 of McFadden (1973), p. 79.
