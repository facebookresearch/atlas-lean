# Entropic uncertainty for local ancestry spectra

This page relates two views of a local ancestry signal along a genomic interval. One view is how its ancestry spreads over Fourier frequencies, measured by the within-individual entropy. The other is how ancestry is correlated along the interval at each scale.

**Setting.** On a genomic interval $[0,L]$, let $p(l) = (p_1(l),\dots,p_K(l))$ be the probabilities that position $l$ descends from each of $K$ reference populations, $\sum_k p_k(l) = 1$. The *spherical representation* is

$$y(l) = \big(\sqrt{p_1(l)},\dots,\sqrt{p_K(l)}\big)^{\mathsf T},$$

a point on the unit sphere of $\mathbb{R}^K$ (${\mathsf T}$ denotes the transpose).

**Folded Fourier spectrum.** Expand $y_k(l) = \sum_{n\in\mathbb{Z}} \hat y_{k,n}\, e^{i 2\pi n l/L}$ and set $\zeta_0 = \sum_k |\hat y_{k,0}|^2$, $\zeta_n = 2\sum_k |\hat y_{k,n}|^2$ for $n \ge 1$. By Parseval, $\sum_n \zeta_n = \frac1L\int_0^L \sum_k p_k(l)\,dl = 1$, so $\{\zeta_n\}$ is a probability distribution over frequencies. The *within-individual entropy* is $S_w = -\sum_n \zeta_n \ln \zeta_n$.

**Autocorrelation.** Extend $y$ $L$-periodically. Let $A(l) = \frac1L\int_0^L y(x)^{\mathsf T} y(x+l)\,dx$ be the average autocorrelation at scale $l$, for $0 \le l \le L$, and let $Q = \int_0^L A(l)^2\,dl$. Let $a = \Big\|\frac1L\int_0^L y(l)\,dl\Big\|^2$ be the mean autocorrelation, where $\|\cdot\|$ is the Euclidean norm. For a density $A^2/Q$ on an interval, $S(A^2) = -\int \frac{A(l)^2}{Q}\ln\frac{A(l)^2}{Q}\,dl$ is its differential entropy.

**Theorem.** For every such signal,
$$S_w \ \ge\ \int_0^L \frac{A(l)^2}{Q}\ln\frac{A(l)^2}{Q}\,dl + \Big(\frac1L\int_0^L A(l)\,dl - 1\Big)\ln 2 + \ln L .$$
The right-hand side is invariant under rescaling the interval. After rescaling $A$ to $[0,2]$ it reads $S_w \ge -S(A^2) + a\ln 2$, where $S(A^2)$ is the differential entropy of the normalized density $A^2/Q$.

## Depends on

- [Parseval's identity on the circle](../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Mean autocorrelation of local ancestry signals](mean-autocorrelation-of-local-ancestry-signals.md)

## Proof depends on

None.

## Expansion

The Wiener–Khinchin relation gives $A(l) = \sum_n \eta_n e^{i2\pi nl/L}$ with $\eta_n = \sum_k |\hat y_{k,n}|^2$, so the spectrum and the autocorrelation form a Fourier pair. Long unbroken ancestry tracts concentrate $\{\zeta_n\}$ at low frequencies (small $S_w$), but fine-scale mosaics spread it out. The inequality follows in three steps. The first applies an entropic uncertainty relation between a sequence and its Fourier transform to the pair $(\eta_n, A)$. The second is a majorization step that compares $\{\eta_n\}$ with $\{\eta_n^2\}$. The third folds $\eta_{\pm n}$ into $\zeta_n$.

## Sources

- T. Xiong, X. Li, M. Yago, J. Mallet, "Admixture of evolutionary rates across a butterfly hybrid zone", eLife 11 (2022) e78135, Appendix 1, Theorem 3, <https://doi.org/10.7554/eLife.78135>, PMCID PMC9246367.
