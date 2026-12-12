# Gaussian local convergence on the integer lattice

For each $n$ take an integer-valued variable with masses $p_{n,k}$, mean $\mu_n$ and finite, positive standard deviation $\sigma_n$. Define $\varphi(x)=e^{-x^2/2}/\sqrt{2\pi}$. In the unit-lattice convention, a Gaussian local limit at rate $\varepsilon_n\to0$ is the condition

$$\sup_{x\in\mathbb R}\left|\sigma_n p_{n,\lfloor\mu_n+x\sigma_n\rfloor}-\varphi(x)\right|\le\varepsilon_n.$$

Here $p_{n,k}=0$ at integers outside the support.

*Formalization note.* The Lean definition takes probability mass functions on the integers with finite second moments, with $\mu_n$ the mean and $\sigma_n$ the square root of the variance, and defines Gaussian local convergence as a predicate on real rate sequences: it holds for $\varepsilon$ exactly when $\varepsilon_n \to 0$ and, for every $n$ and every real $x$, the displayed difference is at most $\varepsilon_n$. The supremum bound is stated pointwise for every real $x$, which is equivalent.

## Expansion

Statement prerequisites:

- [Standard Gaussian density function](../../../../../Probability/distributions/continuous/multivariate-normal-distribution/gaussian-density/std-gaussian-pdfreal.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.9, Definition IX.4 and Eq. (81), p. 695; first paragraph on p. 696](https://ac.cs.princeton.edu/home/AC.pdf).
