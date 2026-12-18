# May-MacArthur niche overlap limit in fluctuating environments

For species packed along a resource spectrum, the smallest eigenvalue of the competition matrix decays like exp(−π²w²/d²), the quantity that May and MacArthur use to argue that fluctuating environments impose a limiting similarity.

Let species $i \in \mathbb{Z}$ lie at positions $id$ on a resource axis with Gaussian utilization functions of common width $w > 0$ and spacing $d > 0$, so their Lotka–Volterra competition coefficients are $\alpha_{ij} = q^{(i - j)^2}$ with $q = \exp\bigl(-d^2/(4w^2)\bigr)$. Let $\lambda_{\min}(n)$ be the smallest eigenvalue of the $n \times n$ section $(\alpha_{ij})_{1 \le i, j \le n}$.

**Theorem (May and MacArthur, 1972).** As $n \to \infty$, $\lambda_{\min}(n)$ decreases to the minimum of the symbol $\sum_k q^{k^2}e^{ik\vartheta}$, attained at $\vartheta = \pi$, which by Poisson summation equals

$$
\lim_{n \to \infty}\lambda_{\min}(n) = \sum_{k \in \mathbb{Z}}(-1)^kq^{k^2} = \frac{2\sqrt\pi\,w}{d}\sum_{m \in \mathbb{Z}}\exp\Bigl(-\frac{(2m + 1)^2\pi^2w^2}{d^2}\Bigr) \sim \frac{4\sqrt\pi\,w}{d}\exp\Bigl(-\frac{\pi^2w^2}{d^2}\Bigr) \quad (d/w \to 0).
$$

May and MacArthur combine this eigenvalue with a linear model of environmental noise to argue that species packing in a randomly fluctuating environment requires $d/w$ of order one, the critical value depending only weakly on the noise level; that stochastic argument is a heuristic of the source and is not part of the statement. The limit is for long arrays: for fixed small $n$, such as $n = 2$ with $\lambda_{\min} = 1 - q$, the smallest eigenvalue is much larger.

## Depends on

None.

## Proof depends on

- [Poisson summation formula for functions with power decay](../../../../../Analysis/harmonic-analysis/fourier-series/poisson-summation-formula.md)
- [Spectral radius formula](../../../../../Analysis/operator-algebras/spectral-radius-formula.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lotka–Volterra competition along a resource spectrum and its Gaussian Toeplitz competition matrix.
2. Spectrum of long Toeplitz sections via the symbol, and its minimum by Poisson summation (Jacobi theta transformation).
3. Asymptotics as d/w tends to 0, and the role of the eigenvalue in the source's stochastic limiting-similarity argument.

## Sources

- [R. M. May and R. H. MacArthur, *Niche overlap as a function of environmental variability*, Proc. Natl. Acad. Sci. USA 69 (1972), 1109-1113](https://doi.org/10.1073/pnas.69.5.1109)
