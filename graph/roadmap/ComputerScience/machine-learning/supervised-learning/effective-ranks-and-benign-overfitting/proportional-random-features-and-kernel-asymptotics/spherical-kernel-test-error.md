# Test error of kernel ridge regression on the sphere

Let $d\ge 2$ and $n\ge 1$ be integers. Write $\mu_d$ for uniform probability measure on the sphere $S_d$ of radius $\sqrt d$ in $\mathbb R^d$. For a real square-integrable target $f_d$ on $S_d$, take independent $x_i\sim\mu_d$ and responses $y_i=f_d(x_i)+\varepsilon_i$ for $1\le i\le n$. The noises are independent $\mathcal N(0,\tau^2)$ variables, independent of the inputs, with $\tau^2\ge 0$.

For a positive semidefinite kernel $H_d(x,z)=h_d(\langle x,z\rangle/d)$ with square-integrable sections, set $X=(x_i)_{i=1}^n$, $y=(y_i)_{i=1}^n$, $K_{ij}=H_d(x_i,x_j)$ and $b_i(x)=H_d(x,x_i)$. With column vectors $y,b(x)$, identity matrix $I_n$ and ridge parameter $\lambda>0$, the kernel ridge fit and its test error are

$$
\widehat f_\lambda(x)=y^\top(K+\lambda I_n)^{-1}b(x),\qquad
R_{\mathrm{KR}}(f_d,X,\lambda)=\int_{S_d}(f_d(x)-\widehat f_\lambda(x))^2\,d\mu_d(x).
$$

The integral holds the training inputs and responses fixed. It compares the fit to the target, not to a noisy test response.

## Depends on

- [Degree projections on the data sphere](data-sphere-degree-projections.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Gaussian (normal) distribution on the real line](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Positive-definite kernel](../../../../../Analysis/hilbert-spaces/positive-definite-kernels/is-pos-def-kernel.md)
- [Kernel Gram matrix](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-gram.md)
- [Kernel ridge regression fit](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-ridge-fit.md)

## Proof depends on

None.

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz and A. Montanari, *Linearized two-layers neural networks in high dimension*, arXiv:1904.12191v3 (2020), [§3, (13) and the paragraph before §3.1](https://arxiv.org/pdf/1904.12191v3#page=14) for the kernel and observations; [§3.2, p. 15, displays before (18) and Assumption 3(a), pp. 15–16](https://arxiv.org/pdf/1904.12191v3#page=15) for the fit, error and integrability. Journal edition: [The Annals of Statistics 49(2) (2021), 1029–1054](https://doi.org/10.1214/20-AOS1990) (not read; unverified).
