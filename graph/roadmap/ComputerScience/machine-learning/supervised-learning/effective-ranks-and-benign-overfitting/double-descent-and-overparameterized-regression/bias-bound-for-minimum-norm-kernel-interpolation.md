# Bias bound for minimum-norm kernel interpolation

Let the points $x_1, \dots, x_n \in \Omega$ be i.i.d., let $K$ be a kernel with $K(x, x) \le M$ for all $x \in \Omega$, let $f_*$ lie in its reproducing kernel Hilbert space $\mathcal{H}$, and let $\mathbf{B}$ be the bias of the minimum-RKHS-norm interpolator in the [bias–variance decomposition](bias-variance-decomposition-of-kernel-interpolation.md). Let $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_n$ be the eigenvalues of the kernel Gram matrix $K(X, X)$ in decreasing order, and let $\delta \in (0, 1)$. Then with probability at least $1 - \delta$,

$$
\mathbf{B} \le \|f_*\|_{\mathcal{H}}^2 \inf_{0 \le k \le n} \left\{ \frac{1}{n} \sum_{j > k} \lambda_j\bigl(K(X, X)\bigr) + 2 \sqrt{\frac{k}{n}} \sqrt{\frac{\sum_{i=1}^n K(x_i, x_i)^2}{n}} \right\} + 3M \sqrt{\frac{\log(2(n+1)/\delta)}{2n}}.
$$

The published Eq. (5.12) prints $\log(2n/\delta)$. Its proof applies, for each of the $n + 1$ values $k = 0, \dots, n$, a deviation bound that holds with probability at least $1 - 2\delta'$, and takes a union bound; with $n + 1$ values this gives $\log(2(n+1)/\delta)$, the constant stated here.

## Depends on

- [Minimum-RKHS-norm kernel interpolator](minimum-norm-kernel-interpolator.md)
- [Bias–variance decomposition of kernel interpolation](bias-variance-decomposition-of-kernel-interpolation.md)

## Proof depends on

None.

## Sources

- T. Liang and A. Rakhlin, *Just interpolate: Kernel "Ridgeless" regression can generalize*, The Annals of Statistics 48(3) (2020), 1329–1347, <https://doi.org/10.1214/19-AOS1849>, Section 5.3, Theorem 3, Eq. (5.12), and its proof (which uses the symmetrization bound of the supplement's Lemma B.4, after S. Mendelson, *A few notes on statistical learning theory*, Advanced Lectures on Machine Learning, LNCS 2600 (2003), Theorems 2.21 and 2.23).
