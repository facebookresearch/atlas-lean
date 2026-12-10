# Fourier coefficient on the additive circle

Let $m$ be Haar probability on $G=\mathbb R/T\mathbb Z$, with $T>0$, and let $V$ be a complex normed vector space. For a function $f:G\to V$ and integer $n$, its Fourier coefficient at $n$ is the Bochner integral

$$\widehat f(n)=\int_G\exp(-2\pi i nx/T)\,f(x)\,dm(x).$$

Multiplication here is complex scalar multiplication in $V$. The integral is taken as zero if $V$ is not complete or the integrand is not Bochner integrable.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), GTM 282, Springer (2020), §11A, definition 11.7, p. 342 (complex integrable functions on the unit circle).
- The mathlib Community, [`fourierCoeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L296), for the stated formulation.
