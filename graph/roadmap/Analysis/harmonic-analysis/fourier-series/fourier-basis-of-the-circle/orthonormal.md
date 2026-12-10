# Orthonormality of the circle characters

Fix $T>0$ and use Haar probability $m$ on $G=\mathbb R/T\mathbb Z$. Write $e_n(x)=\exp(2\pi i nx/T)$ for the character of index $n\in\mathbb Z$ as an element of complex $L^2(G,m)$. These elements are orthonormal: for $j,k\in\mathbb Z$,

$$\int_G\overline{e_j(x)}\,e_k(x)\,dm(x)=\begin{cases}1& j=k,\\0& j\ne k.\end{cases}$$

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), GTM 282, Springer (2020), §11A, result 11.6, p. 341 (unit-circle version).
- The mathlib Community, [`orthonormal_fourier`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L270), for the stated formulation.
