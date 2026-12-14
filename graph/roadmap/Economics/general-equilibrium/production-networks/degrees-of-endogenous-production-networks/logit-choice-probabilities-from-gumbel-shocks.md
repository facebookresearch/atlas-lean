# Logit choice probabilities from Gumbel shocks

Let $K$ be a finite nonempty set and $v_k \in \mathbb{R}$ for $k \in K$. Let $(\varepsilon_k)_{k \in K}$ be independent random variables, each with the Gumbel distribution of scale $\sigma > 0$, whose cumulative distribution function is

$$F(x) = \exp\bigl(-e^{-x/\sigma}\bigr).$$

**Theorem.** Almost surely, $v_k + \varepsilon_k$ has a unique maximizer $k^\ast \in K$, and for every $k \in K$,

$$\Pr(k^\ast = k) = \frac{e^{v_k/\sigma}}{\sum_{l \in K} e^{v_l/\sigma}}.$$

**Proof.** *Ties.* For $k \ne l$, the variable $\varepsilon_k$ has a density and is independent of $\varepsilon_l$. So, conditioning on $\varepsilon_l$, $\Pr(v_k + \varepsilon_k = v_l + \varepsilon_l) = 0$. A finite union of null events is null, so the maximizer is almost surely unique.

*Probabilities.* The density of $\varepsilon_k$ is $f(x) = F'(x) = \sigma^{-1} e^{-x/\sigma} F(x)$. Conditioning on $\varepsilon_k = x$ and using independence,

$$\Pr(k^\ast = k) = \int_{\mathbb{R}} f(x) \prod_{l \ne k} F(x + v_k - v_l)\, dx.$$

Since $F(x + c) = \exp(-e^{-x/\sigma} e^{-c/\sigma})$, the integrand equals $\sigma^{-1} e^{-x/\sigma} \exp(-Q e^{-x/\sigma})$, where

$$Q = \sum_{l \in K} e^{(v_l - v_k)/\sigma},$$

and the term $l = k$ comes from the factor $F(x)$ in $f(x)$. The substitution $u = e^{-x/\sigma}$ gives

$$\Pr(k^\ast = k) = \int_0^\infty e^{-Q u}\, du = \frac{1}{Q} = \frac{e^{v_k/\sigma}}{\sum_{l} e^{v_l/\sigma}}. \qquad \blacksquare$$

## Depends on

- [Gumbel CDF](../../../../Probability/distributions/continuous/the-gumbel-distribution-function-and-its-quantil/gumbel-cdf.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Appendix A, the proof of Lemma 4, which refers to the derivation of these probabilities in Lemma 1 of McFadden (1973), p. 79.
