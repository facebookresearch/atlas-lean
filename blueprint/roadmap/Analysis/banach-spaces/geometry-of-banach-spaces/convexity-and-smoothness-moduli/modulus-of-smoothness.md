# The modulus of smoothness

For a real or complex normed space $E$ and $t\ge0$, put $\rho_E(t)=\sup(\{0\}\cup\{(\|x+ty\|+\|x-ty\|)/2-1:\|x\|=\|y\|=1\})$. The scalar $t$ is real, and $0\le\rho_E(t)\le t$.

## Construction

The cited ball-of-directions formula takes $\|z\|\le t$. For a fixed unit vector $x$ and a unit direction $y$, the symmetric norm average is an even convex function of the real parameter. It is therefore nondecreasing for nonnegative parameters; the supremum over $\|z\|\le t$ equals the one over $z=ty$ in a nonzero space. The triangle inequality bounds each deficit by $t$, and midpoint convexity bounds it below by zero. The inserted zero makes the formula total on the zero space without altering the nonzero case.

## Depends on

- [Normed vector space](../../normed-spaces/normed-space.md)

## Sources

- T. Bonesky, K. S. Kazimierski, P. Maass, F. Schöpfer and T. Schuster, [Minimization of Tikhonov functionals in Banach spaces](https://doi.org/10.1155/2008/192679), *Abstract and Applied Analysis* (2008), Article 192679, §2.1, (2.3) and Definition 2.1(4), pp. 3–4, using the equivalent unit-direction form and the stated empty-set convention.
