# Fourier coefficients of a constant on a circle

Let $T>0$, let $\mu$ be Haar probability measure on $\mathbb R/T\mathbb Z$, and let $E$ be a complex Banach space. For $c\in E$ the constant function $f(x)=c$ has Fourier coefficients

$$
\widehat f(n)=\int_{\mathbb R/T\mathbb Z} e^{-2\pi i nx/T}\,c\,d\mu(x)
=\begin{cases}
c & n=0,\\
0 & n\ne 0,
\end{cases}
\qquad n\in\mathbb Z.
$$

The integral is the Bochner integral and the exponential acts by complex scalar multiplication.

## Sources

- [Mathlib, `fourierCoeff_const`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L617-L626), with [the Fourier coefficient convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L294-L297).
