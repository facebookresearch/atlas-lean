# Genus size law under state-dependent pure birth

This page concerns the number of species per genus when species are added to a genus one at a time at a rate that depends on its current size, while each genus founds new genera at a constant rate. It gives the law of this number, the mean age of a genus of a given size, and the tail regimes of the size.

**Setting.** Within each genus, the number of species $Z = (Z_t)$, with $Z_0 = 1$ at the founding of the genus, is a pure-birth process that jumps from $k$ to $k+1$ at rate $\lambda_k > 0$. Each genus founds daughter genera, each starting with one species, at rate $g$. Because $Z$ never hits $0$, genera never become extinct, and the Malthusian parameter of the generation process equals $g$. $A$ and $S$ are the age and the number of species of a genus, with joint law $\mathbb P(S = k,\ A \in da) = g\,\mathbb P(Z_a = k)\,e^{-g a}\,da$. $\ln$ is the natural logarithm.

**Proposition.** If $Z$ jumps from $k$ to $k+1$ at rate $\lambda_k$, then

$$\mathbb P(S = n) = \frac{g}{g + \lambda_n}\prod_{k=1}^{n-1}\frac{\lambda_k}{g + \lambda_k}, \qquad \mathbb E[A \mid S = n] = \sum_{k=1}^n \frac{1}{g + \lambda_k},$$

and the following are sufficient conditions for the tail behaviour of $S$: if $(\lambda_n)$ is bounded, the tail decays rapidly; if $\ln\lambda_n/\ln n \to c \in (0,1)$, it is heavy but not a power law; if $\ln\lambda_n/\ln n \to c > 1$, one genus blows up in finite time and holds a proportion of all species tending to $1$; if $\lambda_n/n \to s \in (0,\infty)$ (asymptotically linear preferential attachment), $\ln\mathbb P(S = n)/\ln n \to -1 - g/s$. These regimes do not cover every rate sequence: for $\lambda_n = sn$ ($n$ odd) and $\lambda_n = 2sn$ ($n$ even), $\ln\mathbb P(S = n) = -(1 + \tfrac{3g}{4s})\ln n + O(1)$ is a power law although $\lambda_n/n$ has no limit. Analogous regimes appear in urn schemes with preferential attachment.

## Sources

- Amaury Lambert, "Ages, sizes and (trees within) trees of taxa and of urns, from Yule to today", *Philosophical Transactions of the Royal Society B: Biological Sciences* 380 (2025), 20230305, <https://doi.org/10.1098/rstb.2023.0305>. Preprint version: arXiv:2409.14536 (2024), Proposition 3.2 (Section 3), <https://doi.org/10.48550/arXiv.2409.14536>.
