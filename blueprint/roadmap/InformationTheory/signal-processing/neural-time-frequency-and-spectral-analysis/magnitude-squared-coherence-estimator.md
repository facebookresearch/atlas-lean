# Multitaper magnitude-squared coherence estimator

The multitaper magnitude-squared coherence estimator normalizes the squared modulus of the taper-averaged cross-spectrum by the product of the two taper-averaged auto-spectra, requiring at least two tapers or trials to avoid degenerate unit output.

**Definition.** Let $(x_n, y_n)_{n=0}^{N-1}$ be observations of two zero-mean jointly weakly stationary processes with cross-spectral density $S_{xy}(f)$ and strictly positive auto-spectra $S_{xx}(f) > 0$, $S_{yy}(f) > 0$. The population **magnitude-squared coherence** at frequency $f$ is

$$
\gamma_{xy}^2(f) = \frac{|S_{xy}(f)|^2}{S_{xx}(f)\,S_{yy}(f)} \in [0, 1].
$$

Given $K \ge 1$ orthonormal Slepian tapers (or $K$ independent trials) producing eigencoefficients $J_{x,k}(f), J_{y,k}(f) \in \mathbb{C}$ ($k = 0, \dots, K - 1$) with strictly positive auto-spectral sums $\sum_{k=0}^{K-1} |J_{x,k}(f)|^2 > 0$ and $\sum_{k=0}^{K-1} |J_{y,k}(f)|^2 > 0$, the **sample magnitude-squared coherence** is

$$
\widehat{\gamma}_{xy}^2(f) = \frac{\left|\sum_{k=0}^{K-1} J_{x,k}(f)\,\overline{J_{y,k}(f)}\right|^2}{\left(\sum_{k=0}^{K-1} |J_{x,k}(f)|^2\right)\left(\sum_{k=0}^{K-1} |J_{y,k}(f)|^2\right)} \in [0, 1].
$$

By the Cauchy–Schwarz inequality in $\mathbb{C}^K$, $0 \le \widehat{\gamma}_{xy}^2(f) \le 1$; at $K = 1$ the numerator equals the denominator identically ($\widehat{\gamma}_{xy}^2(f) \equiv 1$), so $K \ge 2$ independent tapers or segments is necessary for non-degenerate estimation.

## Depends on

- [Thomson's multitaper spectral estimator](thomson-multitaper-spectral-estimator.md)

## Proof depends on

- [Thomson's multitaper spectral estimator](thomson-multitaper-spectral-estimator.md)

## Sources

- D. R. Brillinger, *Time Series: Data Analysis and Theory*, Classics in Applied Mathematics 36, SIAM, 2001, Sections 2.5 and 7.6, [doi:10.1137/1.9780898719246](https://doi.org/10.1137/1.9780898719246).
- M. R. Jarvis and P. P. Mitra, "Sampling properties of the spectrum and coherency of sequences of action potentials", *Neural Computation* 13(4) (2001), 717–749, Section 4.2, [doi:10.1162/089976601300014312](https://doi.org/10.1162/089976601300014312).
