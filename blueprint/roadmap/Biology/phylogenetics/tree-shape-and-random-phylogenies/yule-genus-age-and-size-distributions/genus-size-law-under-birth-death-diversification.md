# Genus size law under birth–death diversification

This page concerns the number of species per genus when species within each genus are born and die as a linear birth–death process, while each extant genus founds new genera at a constant rate. It gives the law of this number and asks when its tail is a power law.

**Setting.** Within each genus, the number of species $Z = (Z_t)$, with $Z_0 = 1$ at the founding of the genus, is a linear birth–death process: each species gives birth at rate $\lambda$ and dies at rate $\mu$. A genus is extinct when $Z$ hits $0$, and its lifetime $L$ is that extinction time ($L = \infty$ if $Z$ never hits $0$). Each extant genus founds daughter genera, each starting with one species, at rate $g$, with $g\mathbb E[L] \ge 1$. The Malthusian parameter $\eta$ of this generation process is the only positive root of $\psi(x) = x - g + g\,\mathbb E[e^{-xL}]$ ($x > 0$) when $g\mathbb E[L] > 1$, and $\eta = 0$ when $g\mathbb E[L] = 1$. $S$ is the number of species of a genus, with age $A$, whose joint law is $\mathbb P(S = k,\ A \in da) = g\,\mathbb P(Z_a = k)\,e^{-\eta a}\,da$.

**Proposition.** If $Z$ is linear birth–death with rates $\lambda, \mu$ and $r = \lambda - \mu$, let $\eta$ be the Malthusian parameter of the generation process and $F(t) = 1 + \lambda(e^{rt} - 1)/r$ ($F(t) = 1 + \lambda t$ if $r = 0$). Then

$$\mathbb P(S = n) = \frac{g}{\lambda}\int_0^\infty e^{-\eta t}\frac{F'(t)}{F(t)^2}\Big(1 - \frac{1}{F(t)}\Big)^{n-1}dt .$$

If $\lambda > \mu$, $S$ has a power-law tail, $\ln\mathbb P(S = n)/\ln n \to -1 - \eta/r$; if $\lambda = \mu$, $\ln\mathbb P(S = n)/\sqrt n \to -2\sqrt{\eta/\lambda}$ (heavy but not power-law); if $\lambda < \mu$ the tail is geometrically light, bounded by a multiple of $(\lambda/\mu)^n/n$.

## Proof sketch

The tail of $S$ is governed by the competition between the exponential growth rate $\eta$ of the number of genera and the growth rate $r$ of genus size: the ratio $\eta/r$ is the power-law exponent.

## Sources

- Amaury Lambert, "Ages, sizes and (trees within) trees of taxa and of urns, from Yule to today", *Philosophical Transactions of the Royal Society B: Biological Sciences* 380 (2025), 20230305, <https://doi.org/10.1098/rstb.2023.0305>. Preprint version: arXiv:2409.14536 (2024), Proposition 3.1 (Section 3), <https://doi.org/10.48550/arXiv.2409.14536>.
