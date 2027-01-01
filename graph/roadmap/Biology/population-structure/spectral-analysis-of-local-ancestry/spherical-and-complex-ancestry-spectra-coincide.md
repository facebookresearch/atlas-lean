# Spherical and complex ancestry spectra coincide

With two reference populations, local ancestry can be encoded as a real vector of square-root probabilities or as one complex number. This page compares the folded Fourier spectra that these two representations give.

**Setting.** On a genomic interval $[0,L]$, let $p_1(l)$ and $p_2(l)$ be the probabilities that position $l$ descends from each of $K = 2$ reference populations, $p_1(l) + p_2(l) = 1$. The *spherical representation* is $y(l) = \big(\sqrt{p_1(l)},\sqrt{p_2(l)}\big)^{\mathsf T}$ (${\mathsf T}$ denotes the transpose), and the *complex representation* is $z(l) = \sqrt{p_1(l)} + i\sqrt{p_2(l)}$.

**Folded Fourier spectra.** Expand $y_k(l) = \sum_{n\in\mathbb{Z}} \hat y_{k,n}\, e^{i 2\pi n l/L}$ and set $\zeta_0 = \sum_k |\hat y_{k,0}|^2$, $\zeta_n = 2\sum_k |\hat y_{k,n}|^2$ for $n \ge 1$. This is the folded spectrum of $y$. Expand $z(l) = \sum_{n\in\mathbb{Z}} Z_n\, e^{i 2\pi n l/L}$. The folded spectrum of $z$ is $\zeta_0 = |Z_0|^2$ and $\zeta_n = |Z_n|^2 + |Z_{-n}|^2$ for $n \ge 1$.

**Theorem.** For $K = 2$ the spectrum computed from $z$ (with $\zeta_n = |Z_n|^2 + |Z_{-n}|^2$ for $n \ge 1$) coincides with that of $y$.

## Depends on

None.

## Proof depends on

None.

## Sources

- T. Xiong, X. Li, M. Yago, J. Mallet, "Admixture of evolutionary rates across a butterfly hybrid zone", eLife 11 (2022) e78135, Appendix 1, Definitions 7–8, Theorem 2, <https://doi.org/10.7554/eLife.78135>, PMCID PMC9246367.
