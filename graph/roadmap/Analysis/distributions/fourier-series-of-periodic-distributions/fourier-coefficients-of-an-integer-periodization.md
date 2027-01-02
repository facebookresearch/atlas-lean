# Fourier coefficients of a sum of integer translates

Let $f:\mathbb R\to\mathbb C$ be continuous. Assume that for each compact set $K\subset\mathbb R$ the sup norms of the integer translates on $K$ are summable:

$$
\sum_{k\in\mathbb Z}\sup_{x\in K} |f(x+k)|<\infty,
$$

with norm zero on the empty set. Write $F(x)=\sum_{k\in\mathbb Z}f(x+k)$ for the resulting continuous function of period one. For every $m\in\mathbb Z$, its Fourier coefficient on $\mathbb R/\mathbb Z$ equals the Fourier transform of $f$ at $m$:

$$
\int_0^1 F(x)e^{-2\pi i m x}\,dx
=\int_{\mathbb R}f(t)e^{-2\pi i m t}\,dt.
$$

Both integrals use Lebesgue measure, so the circle has total mass one.

## Sources

- Mathlib, [`Real.fourierCoeff_tsum_comp_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/PoissonSummation.lean#L47-L50), with the Fourier conventions of `Mathlib.Analysis.Fourier.PoissonSummation`.
