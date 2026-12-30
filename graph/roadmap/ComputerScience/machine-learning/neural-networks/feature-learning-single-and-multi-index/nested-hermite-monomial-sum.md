# Nested sums of Hermite monomials

Fix positive integers $P,L$, integers $0=P_0<P_1<\cdots<P_L=P$, and positive integer exponents $k_1,\ldots,k_P$. Write $\operatorname{He}_k$ for the monic probabilists' Hermite polynomial, so $\operatorname{He}_k(x)=(-1)^k e^{x^2/2}\frac{d^k}{dx^k}e^{-x^2/2}$. The nested Hermite target on $\mathbb R^P$ is

$$
h(z)=\sum_{\ell=1}^L\prod_{i=1}^{P_\ell}\operatorname{He}_{k_i}(z_i).
$$

In the displayed order, summand $\ell$ introduces the coordinates $P_{\ell-1}+1,\ldots,P_\ell$, with leap size $D_\ell=\sum_{i=P_{\ell-1}+1}^{P_\ell}k_i$. The multilinear specialization takes every $k_i=1$.

## Depends on

- [Hermite expansion and information exponent of a link function](hermite-expansion-and-information-exponent.md)
- [Multi-index target models and Fourier–Hermite expansions](multi-index-model-and-boolean-fourier-expansion.md)
- [Leap complexity of a multi-index target function](leap-complexity-of-multi-index-function.md)

## Proof depends on

None.

## Sources

- E. Abbe, E. Boix-Adserà, and T. Misiakiewicz, SGD learning on neural networks: leap complexity and saddle-to-saddle dynamics, COLT 2023, PMLR 195, published proceedings version, Section 3.3, Equations (11) and (12). https://proceedings.mlr.press/v195/abbe23a/abbe23a.pdf
