# Gaussian local convergence on the integer lattice

For each $n$ take an integer-valued variable with masses $p_{n,k}$, mean $\mu_n$ and finite, positive standard deviation $\sigma_n$. Define $\varphi(x)=e^{-x^2/2}/\sqrt{2\pi}$. In the unit-lattice convention, a Gaussian local limit at rate $\varepsilon_n\to0$ is the condition

$$\sup_{x\in\mathbb R}\left|\sigma_n p_{n,\lfloor\mu_n+x\sigma_n\rfloor}-\varphi(x)\right|\le\varepsilon_n.$$

Here $p_{n,k}=0$ at integers outside the support.

## Depends on

- [Standard Gaussian density function](../../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/multivariate-normal-distribution/gaussian-density/std-gaussian-pdfreal.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.9, Definition IX.4 and Eq. (81), p. 695; first paragraph on p. 696](https://ac.cs.princeton.edu/home/AC.pdf).
