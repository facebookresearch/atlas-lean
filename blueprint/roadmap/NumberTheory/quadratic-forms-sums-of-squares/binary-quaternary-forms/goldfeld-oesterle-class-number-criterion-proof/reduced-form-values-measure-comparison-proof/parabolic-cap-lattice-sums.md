# Lattice sums of a parabolic cap

For every real $R \ge 0$ and every real $\beta$,

$$\sum_{m \in \mathbb{Z}} \bigl(R - (m + \beta)^2\bigr)_+ \le \frac43 R^{3/2} + \frac{\sqrt R}{3} + \frac{\zeta(3)}{\pi^3},$$

where $x_+ = \max(x, 0)$.

The argument. Put $w = \sqrt R$ and $\varphi(u) = (R - u^2)_+$, a continuous function supported on $[-w, w]$, with
Fourier transform $\hat\varphi(\xi) = \int \varphi(u) e^{-2\pi i u \xi} \, du$. For $\xi \ne 0$ and $k = 2\pi\xi$, the function
$F(u) = e^{-iku} \bigl(\frac{i(R - u^2)}{k} - \frac{2u}{k^2} + \frac{2i}{k^3}\bigr)$ has derivative $e^{-iku}(R - u^2)$, so
$\hat\varphi(\xi) = F(w) - F(-w)$, and as $R - w^2 = 0$ and $|e^{-iku}| = 1$, $|\hat\varphi(\xi)| \le 2\bigl(\frac{2w}{k^2} + \frac{2}{|k|^3}\bigr)$; also
$\hat\varphi(0) = \int_{-w}^w (R - u^2) \, du = \frac43 w^3$. Both $\varphi$ and $\hat\varphi$ are $O(|\xi|^{-2})$ at infinity, so the
[Poisson summation formula](../../../../../Analysis/harmonic-analysis/fourier-series/poisson-summation-formula.md)
gives $\sum_m \varphi(m + \beta) = \sum_{n \in \mathbb{Z}} \hat\varphi(n) e^{2\pi i n \beta}$, whose real part is at most
$\hat\varphi(0) + \sum_{n \ne 0} |\hat\varphi(n)| \le \frac43 w^3 + 2 \sum_{n \ge 1} \bigl(\frac{w}{\pi^2 n^2} + \frac{1}{2\pi^3 n^3}\bigr) = \frac43 w^3 + \frac w3 + \frac{\zeta(3)}{\pi^3}$.

## Proof depends on

- [Poisson summation formula for functions with power decay](../../../../../Analysis/harmonic-analysis/fourier-series/poisson-summation-formula.md), for $\sum_m \varphi(m + \beta) = \sum_n \hat\varphi(n) e^{2\pi i n \beta}$

## Sources

- Source: none; the proof is worked out here.
