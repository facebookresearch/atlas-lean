# Fourier Hilbert basis on a circle

For $T>0$, give the circle $G=\mathbb R/T\mathbb Z$ its translation-invariant probability measure $m$. The Fourier Hilbert basis of the complex Hilbert space $L^2(G,m)$ is the integer-indexed orthonormal basis whose member at $n$ is the class of $e_n(x)=\exp(2\pi i nx/T)$. Here $x$ may be represented by any real lift. A Hilbert basis is complete in the norm topology: its complex linear span is dense.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), GTM 282, Springer (2020), §11B, result 11.30, p. 355 (the basis in unit-circle coordinates).
- The mathlib Community, [`fourierBasis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L409), for the stated formulation.
