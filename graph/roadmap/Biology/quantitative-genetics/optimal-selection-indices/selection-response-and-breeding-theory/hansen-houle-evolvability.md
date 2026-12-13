# Hansen-Houle evolvability and conditional evolvability

For a positive definite additive covariance matrix, evolvability along a unit selection direction is bounded below by conditional evolvability, both lie between the extreme eigenvalues, they coincide exactly on eigenvectors, and mean evolvability over random directions is the mean eigenvalue.

Let $G$ be a $k\times k$ positive definite additive genetic covariance matrix ($k\ge1$) with smallest and largest eigenvalues $\lambda_{\min}$ and $\lambda_{\max}$, and for a unit vector $\beta\in\mathbb{R}^k$ define the evolvability $e(\beta)=\beta^\top G\beta$ (the response $G\beta$ projected on $\beta$) and the conditional evolvability $c(\beta)=(\beta^\top G^{-1}\beta)^{-1}$ (the response along $\beta$ when the other directions are held constant).

**Theorem (Hansen and Houle, 2008).** Under the hypotheses above, for every unit vector $\beta$

$$
\lambda_{\min}\le c(\beta)\le e(\beta)\le\lambda_{\max},\qquad c(\beta)=e(\beta)\iff G\beta=e(\beta)\,\beta,
$$

and if $\beta$ is uniformly distributed on the unit sphere then $\mathbb{E}\,e(\beta)=\operatorname{tr}(G)/k$. The middle inequality is Cauchy–Schwarz applied to $1=(\beta^\top G^{1/2}\cdot G^{-1/2}\beta)^2$, and the mean follows from $\mathbb{E}\,\beta\beta^\top=I_k/k$.

## Depends on

None.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Rayleigh quotient is at most the largest eigenvalue](../../../../Chemistry/quantum-chemistry-and-spectroscopy/variational-method-perturbation-theory-and-h-cke/rayleigh-quotient-le-eigenvalues-max.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Evolvability and conditional evolvability of a covariance matrix along a unit direction.
2. Cauchy-Schwarz and Rayleigh-quotient bounds with the equality case.
3. Mean evolvability over uniformly random directions.

## Sources

- [T. F. Hansen and D. Houle, *Measuring and comparing evolvability and constraint in multivariate characters*, Journal of Evolutionary Biology 21 (2008), 1201-1219](https://doi.org/10.1111/j.1420-9101.2008.01573.x)
