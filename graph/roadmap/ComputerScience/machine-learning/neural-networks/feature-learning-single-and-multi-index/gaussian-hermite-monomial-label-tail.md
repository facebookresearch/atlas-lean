# Tail bound for a noisy Gaussian Hermite monomial

Let $P\ge 1$ and $k_1,\ldots,k_P\ge 1$ be integers with $D=\sum_{i=1}^P k_i\ge 2$. Let $G_1,\ldots,G_P$ be independent standard Gaussian variables, and let $\varepsilon$ be independent of them with $\mathbb E[e^{s\varepsilon}]\le e^{K^2s^2/2}$ for every real $s$, where $K>0$. Set $Y=\prod_{i=1}^P\operatorname{He}_{k_i}(G_i)+\varepsilon$, using monic probabilists' Hermite polynomials rather than their unit-norm rescalings. There exist constants $c,C>0$ depending only on $D$ and $K$ such that, for every $z\ge 0$,

$$
\mathbb P\{|Y|\ge z+c\}\le \exp(-Cz^{2/D}).
$$

## Depends on

- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)
- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)

## Proof depends on

None.

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, SGD learning on neural networks: leap complexity and saddle-to-saddle dynamics, COLT 2023, PMLR 195, published proceedings version, Appendix C.4, Lemma 16, first inequality of Equation (53) and its proof. https://proceedings.mlr.press/v195/abbe23a/abbe23a.pdf
