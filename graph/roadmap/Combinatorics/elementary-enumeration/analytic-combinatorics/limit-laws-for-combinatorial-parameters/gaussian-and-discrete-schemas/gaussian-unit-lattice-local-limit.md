# Gaussian local convergence on the integer lattice

For each $n\in\mathbb N$ take an integer-valued variable with finite second moment, masses $p_{n,k}$ for all $k\in\mathbb Z$, mean $\mu_n$ and finite, positive standard deviation $\sigma_n$. Here $\mu_n$ is the expectation of that variable and $\sigma_n$ is the square root of its variance. Define $\varphi(x)=e^{-x^2/2}/\sqrt{2\pi}$. In the unit-lattice convention, Gaussian local convergence is the predicate $C$ on real rate sequences defined by

$$C(\varepsilon)\iff
\varepsilon_n\to0\quad\text{and}\quad
\forall n\in\mathbb N,\ \forall x\in\mathbb R,\quad
\left|\sigma_n p_{n,\lfloor\mu_n+x\sigma_n\rfloor}-\varphi(x)\right|
\le\varepsilon_n.$$

The bound is uniform over all real $x$ for each $n$, expressed pointwise instead of using a supremum.

Here $p_{n,k}=0$ at integers outside the support.

## Expansion

Statement prerequisites:

- [Standard Gaussian density function](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-pdfreal.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.9, Definition IX.4 and Eq. (81), p. 695; first paragraph on p. 696](https://ac.cs.princeton.edu/home/AC.pdf).
