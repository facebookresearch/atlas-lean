# Uniform convergence from summable Fourier coefficients

Let $T>0$ and let $f:\mathbb R/T\mathbb Z\to\mathbb C$ be continuous. Use Haar probability $m$ and write

$$
\widehat f(k)=\int e^{-2\pi i k x/T}f(x)\,dm(x)\qquad(k\in\mathbb Z).
$$

If the family $(\widehat f(k))_{k\in\mathbb Z}$ is summable, the series

$$
\sum_{k\in\mathbb Z}\widehat f(k)e^{2\pi i k x/T}
$$

has sum $f$ in the uniform norm on continuous functions. The partial sums here range over finite subsets of $\mathbb Z$, directed by inclusion.

## Sources

- Mathlib: [hasSum_fourier_series_of_summable](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L492 "hasSum_fourier_series_of_summable").
