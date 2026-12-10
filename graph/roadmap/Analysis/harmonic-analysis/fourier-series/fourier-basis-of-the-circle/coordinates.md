# Coordinates in the circle Fourier basis

Let $T>0$ and equip $G=\mathbb R/T\mathbb Z$ with Haar probability $m$. For $f\in L^2(G,m;\mathbb C)$ and $n\in\mathbb Z$, the $n$th coordinate of $f$ under the Fourier Hilbert basis representation in $\ell^2(\mathbb Z;\mathbb C)$ is the Fourier coefficient $\widehat f(n)=\int_G \exp(-2\pi i nx/T)f(x)\,dm(x)$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), GTM 282, Springer (2020), §11A, the coefficient formula preceding definition 11.7, p. 342, and §11B, result 11.30, p. 355 (unit-circle coordinates).
- The mathlib Community, [`fourierBasis_repr`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L421), for the stated formulation.
