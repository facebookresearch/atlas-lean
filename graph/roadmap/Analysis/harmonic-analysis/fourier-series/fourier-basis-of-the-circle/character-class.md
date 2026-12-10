# The exponential characters as Lebesgue-space elements

Let $G=\mathbb R/T\mathbb Z$ for $T>0$, with Haar probability $m$. For $1\le p\le\infty$ and $n\in\mathbb Z$, the $n$th character in complex $L^p(G,m)$ is the almost-everywhere class of the continuous function $x\mapsto\exp(2\pi i nx/T)$ on $G$, computed using a real representative of $x$.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), GTM 282, Springer (2020), §11A, definition 11.5 and result 11.6, p. 341 ($L^p$ on the unit circle and the characters in $L^2$).
- The mathlib Community, [`fourierLp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircle.lean#L250), for the stated formulation.
