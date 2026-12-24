# The affine hull of the initial heat measure from derivatives at one point

Fix $k>0$. Let $\mu$ be a nonzero finite positive Borel measure on $\mathbb R^n$, $n\ge1$. No first or second moment condition on $\mu$ is required. Its free heat evolution at time $t>0$ is

$$
 u(x,t)=\int K_t(x-y)\,d\mu(y),\qquad K_t(z)=(4\pi kt)^{-n/2}\exp(-|z|^2/(4kt)),
$$

so $K_t$ is the fundamental solution of the heat equation with unit diffusivity, taken at time $kt$. The support $\operatorname{supp}\mu$ is the set of points $y$ such that every open ball centred at $y$ has positive $\mu$-measure, and $\operatorname{aff}$ denotes the affine hull of a set, the smallest affine subspace of $\mathbb R^n$ containing it.

At any one known point $x\in\mathbb R^n$ and positive time $t$ set $s=2kt$, $m=x+s\nabla_x\log u(x,t)$ and $C=sI+s^2\nabla_x^2\log u(x,t)$. Here $I$ is the $n\times n$ identity matrix, $|\cdot|$ is the Euclidean norm, $u(\cdot,t)$ is positive and twice continuously differentiable, $\nabla_x$ and $\nabla_x^2$ are the gradient and the Hessian matrix in the spatial variable, and $\operatorname{ran}C$ is the range (column space) of the matrix $C$. The affine hull of the initial support is exactly

$$
 \operatorname{aff}(\operatorname{supp}\mu)=m+\operatorname{ran} C.
$$

More precisely, $m$ and $C$ are the mean and covariance of the probability measure $K_t(x-y)\,d\mu(y)/u(x,t)$. Thus $C$ is positive semidefinite, and its rank is the dimension of the initial affine hull, independent of the observation point and time. This identifies the smallest affine subspace carrying all the initial mass, not the support set itself.

## Depends on

- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md)
- [Hessian matrix](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)
- [Covariance matrix](../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/covariance-matrix.md)
- [Orthogonal complement in a Hilbert space](../../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md)
- [Range of a linear map as a subspace of its target](../../../../Algebra/modules/range-linear-map.md)

## Proof depends on

- [Multivariate Tweedie score and denoiser identity](../../../../ComputerScience/machine-learning/diffusion-and-flow-generative-models/score-matching-and-tweedie/multivariate-tweedie-score-denoiser-identity.md)
- [The heat kernel is positive](../heat-equation/heat-kernel-pos.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Related topics

- [Multivariate Tweedie formula for general priors](../../../../ComputerScience/machine-learning/diffusion-and-flow-generative-models/score-matching-and-tweedie/multivariate-tweedie-score-denoiser-identity.md): the Gaussian denoising mean is another interpretation of the first derivative. The affine support here also uses the second derivative.

## Expansion

A good expansion links:

- A page defining the support of a Borel measure on $\mathbb R^n$.
- A page defining the affine hull of a subset of $\mathbb R^n$.
- Regularity of the heat evolution of a finite measure: $u(\cdot,t)$ is positive and twice continuously differentiable, with first and second derivatives taken under the integral.
- Log-derivatives as tilted moments: $m$ and $C$ are the mean and covariance of $K_t(x-y)\,d\mu(y)/u(x,t)$.
- Kernel and range of a covariance matrix: $Cv=0$ exactly when $v\cdot(Y-m)=0$ almost surely, and $\operatorname{ran}C=(\ker C)^\perp$.
- Mutually absolutely continuous measures have the same support.
- The affine hull of the support of a measure on $\mathbb R^n$ is the smallest affine subspace whose complement is null.
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.4, (3.2.20)–(3.2.24), printed pp. 111–112, for the Euclidean Gaussian heat kernel $K_t$ with diffusivity $k$ and the convolution formula for the heat evolution of an initial function.

- B. Efron, *Tweedie’s formula and selection bias*, J. Amer. Statist. Assoc. 106 (2011), 1602–1614, §2, (2.4)–(2.8), gives the scalar posterior mean and variance identities, allowing priors with atoms. C. Meng, Y. Song, W. Li and S. Ermon, *Estimating High Order Gradients of the Data Distribution by Denoising*, NeurIPS 2021, (4), p. 3 and Theorem 1, (9), p. 4 of arXiv:2111.04726v1, gives the multivariate identities for a prior density. Subtracting the outer product of the mean gives the covariance identity. The affine-hull recovery for finite measures, the rank invariance and the example distinguishing supports are derived here.
