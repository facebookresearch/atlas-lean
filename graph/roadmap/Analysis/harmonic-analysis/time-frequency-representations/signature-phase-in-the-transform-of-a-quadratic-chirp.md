# Signature phase in the transform of a quadratic chirp

Let $B$ be an invertible real symmetric $n\times n$ matrix, $n\ge1$. Write $s$ for the number of positive eigenvalues minus the number of negative ones, with multiplicities. For the unitary angular-frequency Fourier transform, with forward phase $e^{-ik\cdot x}$ and prefactor $(2\pi)^{-n/2}$, one has

$$\mathcal F\!\left[e^{-i x^{\mathsf T}Bx/2}\right](k)=|\det B|^{-1/2}e^{-i\pi s/4}\,e^{i k^{\mathsf T} B^{-1}k/2}.$$

This is an identity of tempered distributions, including when the quadratic form takes both signs. Neither side has to decay at infinity. The determinant controls the amplitude, while the positive and negative eigenvalue counts determine the constant phase.

## Depends on

- [Fourier transform on the Schwartz space](../fourier-transform/fourier-transform-clm.md): use the continuous transform on Schwartz tests and then its dual; the frequency on the linked page is $k/(2\pi)$.
- [Tempered distribution](../../distributions/tempered-distributions/definitions-and-examples/tempered-distribution.md): both sides are bounded continuous functions, read as tempered distributions by integration against Schwartz functions, and the transform of a tempered distribution $T$ is $\langle\mathcal F T,\varphi\rangle=\langle T,\mathcal F\varphi\rangle$.

## Proof depends on

- [The quadratic form of a symmetric matrix in an orthonormal eigenbasis](../../../LinearAlgebra/positive-definite-matrices/trace-and-eigenvalue-inequalities/von-neumann-s-trace-inequality/inner-to-euclidean-lin-self-eq-sum.md): write $x$ and $k$ in the same real orthonormal eigenbasis of $B$. Lebesgue measure is unchanged and the quadratic form is $\sum_j b_j x_j^2$.
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): after multiplying by $e^{-\varepsilon|x|^2/2}$ with $\varepsilon>0$, the integrand is absolutely integrable and separates into one factor for each eigenvalue.
- [Fourier transform of a Gaussian on a real inner product space](gaussian-fourier-transform.md): the one-dimensional formula gives $(\varepsilon+ib_j)^{-1/2}\exp[-k_j^2/(2(\varepsilon+ib_j))]$ in each coordinate, with the root continued from the positive real axis. Its prefactor tends to $|b_j|^{-1/2}e^{-i\pi\operatorname{sgn}(b_j)/4}$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on the frequency side the modulus of the product is at most $\prod_j |b_j|^{-1/2}$, and on the spatial side the damped function has modulus at most one. Pair with integrable Schwartz tests, using $\int(\mathcal F u_\varepsilon)\varphi=\int u_\varepsilon\,\mathcal F\varphi$ for the integrable damped function $u_\varepsilon$ (from the product-integral page), and let $\varepsilon\downarrow0$ on both sides.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=200), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.A, Remark 5.2.A.2(d), (5.2.A.5)–(5.2.A.6), p. 190, specializing the symmetric quadratic form from part (a), p. 189, to $A=iB$. The displayed signature law is stated there; Gaussian damping above verifies its distributional interpretation. The normalization here is $\kappa=\sqrt{2\pi}$ in the multidimensional convention on p. 189.
- The mathlib Community, *mathlib4*, [`Matrix.IsHermitian.spectral_theorem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean#L143-L145), for orthogonal diagonalization over the reals only, not the oscillatory transform.
