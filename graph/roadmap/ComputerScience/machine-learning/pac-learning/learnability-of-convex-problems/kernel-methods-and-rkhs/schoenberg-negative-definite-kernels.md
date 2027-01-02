# Schoenberg's theorem on conditionally negative definite kernels

A symmetric kernel with zero diagonal is conditionally negative definite iff $e^{-t\psi}$ is positive definite for all $t > 0$, iff it is a squared Hilbert-space distance; hence $e^{-t\|x-y\|^p}$ is positive definite for $0 < p \le 2$.

Let $X$ be a nonempty set and $\psi : X \times X \to \mathbb{R}$ symmetric with $\psi(x, x) = 0$. $\psi$ is conditionally negative definite if $\sum_{i,j} c_i c_j \psi(x_i, x_j) \le 0$ for all $n$, all $x_1, \dots, x_n \in X$ and all $c \in \mathbb{R}^n$ with $\sum_i c_i = 0$.

**Theorem (Schoenberg).** The following are equivalent:
1. $\psi$ is conditionally negative definite;
2. for every $t > 0$, the kernel $\exp(-t\,\psi(x, y))$ is positive semidefinite;
3. there are a real Hilbert space $\mathcal{H}$ and a map $\Phi : X \to \mathcal{H}$ with

$$
\psi(x, y) = \|\Phi(x) - \Phi(y)\|_{\mathcal{H}}^{2} \quad \text{for all } x, y \in X .
$$

In particular a metric space $(X, d)$ embeds isometrically in a Hilbert space iff $d^2$ is conditionally negative definite, and for $X = \mathbb{R}^m$ and $0 < p \le 2$ the kernels $\exp(-t\|x - y\|^p)$, $t > 0$, are positive definite (for $p = 2$ the Gaussian kernel).

## Expansion

(3 ⇒ 1) Expanding $\|\Phi(x_i) - \Phi(x_j)\|^2$ and using $\sum c_i = 0$ kills the norm terms, leaving $-2\|\sum_i c_i\Phi(x_i)\|^2 \le 0$. (1 ⇒ 3) Fix $x_0$ and show $\frac{1}{2}(\psi(x, x_0) + \psi(y, x_0) - \psi(x, y))$ is positive semidefinite; its RKHS supplies $\Phi$. (1 ⇔ 2) uses the Schur product theorem and the power series of the exponential for one direction, and differentiation at $t = 0$ of $1 - e^{-t\psi}$ for the other. The power case $p < 2$ follows because $\|x-y\|^p$ is a positive mixture of $1 - e^{-s\|x-y\|^2}$ via a Bernstein-function representation. A good expansion adds pages for conditionally negative definite kernels, the base-point construction and Schur products.

## Depends on

- [The kernel of an RKHS is a positive-definite kernel](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/is-pos-def-kernel-kernel-value.md)
- [Kernel Gram matrix is positive semidefinite](../../../../../Analysis/hilbert-spaces/representer-theorem/pos-semidef-kernel-gram.md)

## Proof depends on

- [The kernel of an RKHS is a positive-definite kernel](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/is-pos-def-kernel-kernel-value.md)
- [Canonical feature map of a reproducing kernel Hilbert space](../../../../../Probability/convergence-of-measures/distances-between-probability-measures/kernel-mean-embeddings-and-maximum-mean-discrepa/reproducing-kernel/feature-map.md)

## Sources

- I. J. Schoenberg, *Metric spaces and positive definite functions*, Transactions of the American Mathematical Society 44(3) (1938), Theorems 1 and 2 (metric embeddings and positive definite functions). <https://doi.org/10.1090/s0002-9947-1938-1501980-0>
- Christian Berg, Jens Peter Reus Christensen, Paul Ressel, *Harmonic Analysis on Semigroups*, Springer Graduate Texts in Mathematics 100 (1984), Chapter 3 (conditionally negative definite kernels and Schoenberg's theorem). <https://doi.org/10.1007/978-1-4612-1128-0>
