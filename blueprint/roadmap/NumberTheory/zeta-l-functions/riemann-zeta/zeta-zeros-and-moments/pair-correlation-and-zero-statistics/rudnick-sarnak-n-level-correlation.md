# Rudnick–Sarnak $n$-level correlation theorem for zeta zeros

Assuming the Riemann hypothesis, for every $n \ge 2$ and every symmetric translation-invariant Schwartz test function whose Fourier transform is supported in $\sum_{j=1}^n |\xi_j| < 2$, the $n$-level correlation of normalized zeta zeros converges to the GUE determinantal density.

Assume the Riemann hypothesis, and list the positive ordinates of nontrivial zeros of $\zeta(s)$ with multiplicity as $0 < \gamma_1 \le \gamma_2 \le \cdots$, setting the unit-mean-spacing normalization $\tilde{\gamma}_j := \frac{\gamma_j \log \gamma_j}{2\pi}$ for $\gamma_j > 1$. Let $n \ge 2$ be an integer, and let $f \colon \mathbb{R}^n \to \mathbb{C}$ be a smooth function satisfying:

1. $f$ is symmetric under all permutations of its $n$ coordinates;
2. $f(x_1 + t, \dots, x_n + t) = f(x_1, \dots, x_n)$ for all $t \in \mathbb{R}$;
3. $f(x)$ decays rapidly as $|x| \to \infty$ in the hyperplane $\sum_{j=1}^n x_j = 0$;
4. the Fourier transform $\hat{f}(\xi_1, \dots, \xi_n)$ (supported on $\sum_{j=1}^n \xi_j = 0$) vanishes outside the open $\ell^1$-ball $\sum_{j=1}^n |\xi_j| < 2$.

Then as $N \to \infty$,

$$
\lim_{N \to \infty} \frac{1}{N} \sum_{\substack{1 \le j_1, \dots, j_n \le N \\ j_1, \dots, j_n \text{ distinct}}} f(\tilde{\gamma}_{j_1}, \dots, \tilde{\gamma}_{j_n})
= \int_{\mathbb{R}^n} f(x_1, \dots, x_n) \det\!\left(\frac{\sin(\pi(x_a - x_b))}{\pi(x_a - x_b)}\right)_{1 \le a, b \le n} \delta\!\left(\frac{x_1 + \dots + x_n}{n}\right) dx_1 \cdots dx_n,
$$

where $\delta$ denotes the Dirac measure on the hyperplane $\sum_{j=1}^n x_j = 0$ and $\sin(\pi u)/(\pi u) = 1$ at $u = 0$. For $n = 2$, this recovers Montgomery's pair-correlation theorem for $|\alpha| < 1$.

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../../../Probability/point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)

## Proof depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin](../../../../../Probability/point-processes/determinantal-spectral-processes/gaudin-mehta-sine-kernel-limit.md)
- [Weil explicit formula for the zeta zero configuration](../../zeros-of-the-riemann-zeta-function/weil-explicit-formula-for-zeta.md)
- [Riemann–von Mangoldt formula for $N(T)$](../explicit-formulas-and-zero-distribution/riemann-von-mangoldt-formula.md)
- [Montgomery's pair-correlation theorem for $|\alpha| < 1$](montgomery-pair-correlation-theorem.md)

## Expansion

Break the proof into: (1) replacing the sharp cutoff $1 \le j_r \le N$ by a smooth localized test function $h$ on ordinates via the $n$-level smoothed correlation sum $R_n(T, f, h)$ (Rudnick–Sarnak Theorem 1.1 for $m = 1$, which holds unconditionally for entire $f$ and $h$); (2) expressing the $n$-fold zero sum via inclusion–exclusion into products of linear zero statistics $C_n(T, f, h)$ and applying Weil's explicit formula to convert each factor into prime-power sums $\sum_p \frac{\log p}{p^{1/2}} \hat{\phi}(\log p)$; (3) proving that inside the support region $\sum_{j=1}^n |\xi_j| < 2$ all non-diagonal prime combinations contribute $o(T \log T)$ while the diagonal pairings match the cumulants of the GUE sine-kernel determinantal process via a combinatorial identity of Rudnick–Sarnak (Section 4); and (4) unsmoothing the cutoff $h$ under RH to pass from Theorem 1.1 to Theorem 1.2.

## Sources

- Z. Rudnick and P. Sarnak, *Zeros of principal $L$-functions and random matrix theory*, [Duke Math. J. 81 (1996), no. 2, 269–322](https://doi.org/10.1215/S0012-7094-96-08115-6), Theorems 1.1 and 1.2 (specialized to $m = 1$, $\zeta(s)$).
