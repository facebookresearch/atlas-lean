# Distributional half-wave trace

Let $(M,g)$ be a compact smooth Riemannian manifold without boundary, of dimension $n\ge 1$. Let $E_0\le E_1\le\cdots$ list the eigenvalues of $-\Delta_g$ in nondecreasing order with multiplicity, including zero. Put $\nu_j=\sqrt{E_j}$.

The **half-wave trace** with the positive sign is the distribution on the real time axis

$$
S(t)=\operatorname{Tr}\!\left(e^{it\sqrt{-\Delta_g}}\right)
=\sum_{j\ge 0}e^{it\nu_j}.
$$

This notation means that for each complex-valued $\varphi\in C_c^\infty(\mathbb R)$,

$$
\langle S,\varphi\rangle
=\sum_{j\ge 0}\int_{\mathbb R}e^{it\nu_j}\varphi(t)\,dt.
$$

It does not require the operator at a fixed time to be trace class.

## Depends on

- [Laplace–Beltrami operator](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md)
- [Weyl's eigenvalue counting law with sharp Hörmander remainder](sharp-weyl-eigenvalue-counting-law.md): use the enumeration $E_j=\lambda_j$ of the eigenvalues of $-\Delta_g$ with multiplicity.
- [Nonnegative discrete spectrum](../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/nonnegative-discrete-spectrum.md): the eigenvalues are $E_j=\nu_j^2$, counted with multiplicity.
- [Convergence of test functions](../../distributions/spaces-of-test-functions/convergence-of-test-functions.md): use complex test functions on the real line.

## Proof depends on

- [Weyl's eigenvalue counting law with sharp Hörmander remainder](sharp-weyl-eigenvalue-counting-law.md): bound the number of frequencies in a dyadic interval.
- [Schwartz functions and their seminorm topology](../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md): use the seminorms controlling polynomial decay.
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md): evaluate the transform of the test function at $-\nu_j/(2\pi)$.

## Sources

- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, arXiv:1504.02000v1][zelditch2015inverseV1], 8 April 2015, (1) on p. 1 for the spectrum, §1.1 (3) on p. 5 for the sum and §1.3 (5) on p. 6 for the group and its distributional trace.
- Steve Zelditch, [*Survey on the Inverse Spectral Problem*, *Notices of the ICCM* 2(2) (2014), 1–20][zelditch2014inverse] (not read; unverified).
- Mathlib, [`HasCompactSupport.toSchwartzMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L546-L557 "HasCompactSupport.toSchwartzMap"), [`SchwartzMap.norm_pow_mul_le_seminorm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Distribution/SchwartzSpace/Basic.lean#L443-L446 "SchwartzMap.norm_pow_mul_le_seminorm") and [`Real.fourier_real_eq_integral_exp_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/FourierTransform.lean#L488-L491 "Real.fourier_real_eq_integral_exp_smul") for the test functions, decay and sign convention.

[zelditch2015inverseV1]: https://arxiv.org/abs/1504.02000v1
[zelditch2014inverse]: https://intlpress.com/site/pub/files/_fulltext/journals/iccm/2014/0002/0002/ICCM-2014-0002-0002-a001.pdf
