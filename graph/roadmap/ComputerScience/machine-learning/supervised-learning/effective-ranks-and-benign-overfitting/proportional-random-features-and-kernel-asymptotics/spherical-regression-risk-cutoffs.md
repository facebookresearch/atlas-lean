# Polynomial-scale risk for spherical kernels and random features

The kernel ridge problem is to pin down when the test error approaches the energy in degrees above a cutoff. The comparison for the best fit in the sample span, rather than a ridge fit, is [Fixed-kernel lower bound for high-dimensional spherical targets](../../../neural-networks/feature-learning-single-and-multi-index/fixed-kernel-lower-bound-for-single-index-models.md).

For the ridge comparison in Ghorbani, Mei, Misiakiewicz and Montanari, fix an integer $\ell\ge 0$ and a constant $\delta>0$. As $d\to\infty$, the sample sizes satisfy

$$
\frac{n}{d^\ell\log d}\longrightarrow\infty,\qquad n=O(d^{\ell+1-\delta}).
$$

Use independent uniform inputs $X=(x_1,\ldots,x_n)$ on $S_d$ of radius $\sqrt d$ in $\mathbb R^d$, a fixed sequence of real targets $f_d\in L^2(\mu_d)$ for uniform probability measure $\mu_d$, and independent centered Gaussian noise of variance $\tau^2\ge 0$ as in the spherical test error. For the kernel $H_d(x,z)=h_d(\langle x,z\rangle/d)$, take the level-$\ell$ spectral condition, the requirement that $\int f_d\,d\mu_d=0$ when $h_d$ has zero mean, and a choice $0<\lambda<\lambda_*(d,\ell)$. This range is empty in a dimension where $\lambda_*(d,\ell)=0$, and the spectral condition fails there (see the threshold page); centering the target does not change this. For each $\epsilon>0$ the event of interest is

$$
\left|R_{\mathrm{KR}}(f_d,X,\lambda)-\|P_{>\ell}f_d\|_2^2\right|
\le\epsilon\big(\|f_d\|_2^2+\tau^2\big).
$$

Here the norms are in $L^2(\mu_d)$. The ridge comparison asks for hypotheses under which this event has high probability for every $\epsilon>0$, where high probability means probability tending to one over the training sample, including the noise, as $d\to\infty$.

The node also covers the random-feature analogue in Mei, Misiakiewicz and Montanari, Theorem 2. It has its own requirements, separate from the kernel ridge ones: the fitted function is $N^{-1}\sum_j a_j\bar\sigma_d(\langle x,\theta_j\rangle/\sqrt d)$ with penalty $(\lambda/N)\|a\|_2^2$; the penalty may be $\lambda=0$ identically; the noise variance is strictly positive; and the error bound carries the extra term $\|P_{>s}f_d\|_{L^{2+\eta}}^2$ (with $S$ in place of $s$ in the second regime) for some $\eta>0$. The setting is ridge regression on $N$ random features $x\mapsto\bar\sigma_d(\langle x,\theta_j\rangle/\sqrt d)$ with $\theta_1,\ldots,\theta_N$ independent and uniform on $S_d$, an activation $\bar\sigma_d$ satisfying their Assumption 3, $d^{s+\delta_0}\le n\le d^{s+1-\delta_0}$ and $d^{S+\delta_0}\le N\le d^{S+1-\delta_0}$ for fixed integers $s,S\ge0$ and $\delta_0>0$, and one of $n,N$ at least $d^{\delta}$ times the other for some $\delta>0$. There the cutoff degree in place of $\ell$ is $s$ when $N\ge nd^{\delta}$ and $S$ when $n\ge Nd^{\delta}$.

## Depends on

- [Degree projections on the data sphere](data-sphere-degree-projections.md)
- [Gegenbauer coefficients of a spherical kernel](spherical-kernel-coefficients.md)
- [Spectral condition and ridge threshold for spherical kernels](spherical-kernel-ridge-threshold.md)
- [Test error of kernel ridge regression on the sphere](spherical-kernel-test-error.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Gaussian (normal) distribution on the real line](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Positive-definite kernel](../../../../../Analysis/hilbert-spaces/positive-definite-kernels/is-pos-def-kernel.md)
- [Kernel ridge regression fit](../../../../../Analysis/hilbert-spaces/representer-theorem/kernel-ridge-fit.md)

## Proof depends on

- [Addition formula on the data sphere](data-sphere-addition-formula.md)
- [Mixed fourth moments of spherical harmonic design matrices](spherical-design-mixed-moments.md)
- [Matrix Bernstein inequality, Hermitian case](../../../../../Probability/concentration-inequalities/matrix-concentration-inequalities/matrix-bernstein.md)

## Expansion

- Identify the hypotheses justifying the diagonal identity $h_d(1)=\sum_{k\ge0}B(d,k)\xi_{d,k}(h_d)$ in the sample matrix expansion of §10.1, Step 1; an expansion in $L^2(\nu_d)$ does not determine the value at the single point $1$. Specify the measure and scaling in the centering condition.
- Determine which dimensions the spectral condition covers: a vanishing coefficient of degree at most $\ell$ makes the threshold zero whatever the target, and a zero tail sum lies outside the quotient.
- Separate the high-degree Gram matrix estimate (Proposition 3), the low-degree concentration bound (Lemma 11) and the two inverse matrix estimates (Lemmas 13–14) before stating the high-probability risk bound.
- Treat the random-feature analogue separately from the kernel ridge matrix estimates, tracking on their own: the $1/N$ feature normalization and $(\lambda/N)\|a\|_2^2$ penalty of (16), the zero-penalty convention ($\lambda=O_d(1)$, or $O_d(n/N)$ in the second regime, including $\lambda=0$), the strictly positive noise variance, the extra $L^{2+\eta}$ tail term in (30)–(31), Assumption 3 and both sample-to-feature regimes of Theorem 2.

## Sources

- B. Ghorbani, S. Mei, T. Misiakiewicz and A. Montanari, *Linearized two-layers neural networks in high dimension*, arXiv:1904.12191v3 (2020), [§2, p. 9](https://arxiv.org/pdf/1904.12191v3#page=9) for asymptotic notation, [§§3.1–3.2, Theorems 3–4, (16)–(21)](https://arxiv.org/pdf/1904.12191v3#page=15) for the two comparisons, and [§10, pp. 50–59](https://arxiv.org/pdf/1904.12191v3#page=50) for the matrix steps. Journal edition: [The Annals of Statistics 49(2) (2021), 1029–1054, Theorems 3 and 4](https://doi.org/10.1214/20-AOS1990) (not read; unverified).
- S. Mei, T. Misiakiewicz and A. Montanari, *Generalization error of random features and kernel methods: hypercontractivity and kernel matrix concentration*, arXiv:2101.10588v1 (2021), [§2.2, (16)–(17)](https://arxiv.org/pdf/2101.10588v1#page=11), [§2.4, Assumption 3 and Theorem 2, (25)–(31), pp. 14–16](https://arxiv.org/pdf/2101.10588v1#page=14) and [Appendix D.1, pp. 69–72](https://arxiv.org/pdf/2101.10588v1#page=69) for the random-feature comparison. Journal edition: *Generalization error of random feature and kernel methods: Hypercontractivity and kernel matrix concentration*, [Applied and Computational Harmonic Analysis 59 (2022), 3–84, Theorem 2](https://doi.org/10.1016/j.acha.2021.12.003) (not read; unverified).
