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

- [The heat evolution of a finite measure is positive and twice differentiable](heat-evolution-of-a-finite-measure-is-positive-and-twice-differentiable.md): $u(\cdot,t)$ is positive and twice continuously differentiable.
- [Log-derivatives of a heat evolution as tilted moments](log-derivatives-of-a-heat-evolution-as-tilted-moments.md): $m$ and $C$ are the mean and covariance of the tilted measure.
- [Kernel and range of a covariance matrix](../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/kernel-and-range-of-a-covariance-matrix.md): positive semidefiniteness, the kernel as almost sure orthogonality, and $\operatorname{ran}C=(\ker C)^\perp$.
- [A finite reference measure is dominated by its integrable density exactly at positivity](../../../../MeasureTheory/absolute-continuity-densities/weighted-measure-support/with-density-reverse-ac-iff-positive.md): a measure with an integrable density is absolutely continuous with respect to the finite reference measure, and conversely exactly when the density is positive almost everywhere.
- [The heat kernel is positive](../heat-equation/heat-kernel-pos.md)
- [Absolutely continuous measures have smaller support](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/absolutely-continuous-measures-have-smaller-support.md): absolute continuity gives inclusion of supports.
- [The affine span of the support of a measure](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/affine-span-of-the-support-of-a-measure.md): the smallest affine subspace with null complement.
- [The integral of a function with values in a closed convex set lies in the set](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/integrals-stay-in-closed-convex-sets.md): the mean of a probability measure carried by a closed convex set lies in it.
- An affine subspace of a finite-dimensional normed space is closed (Mathlib, `AffineSubspace.isClosed_of_finiteDimensional`) and convex (Mathlib, `AffineSubspace.convex`).
- A subspace of a finite-dimensional inner product space equals the orthogonal complement of its orthogonal complement (Mathlib, `Submodule.orthogonal_orthogonal`).

## Related topics

- [Multivariate Tweedie formula for general priors](../../../../ComputerScience/machine-learning/diffusion-and-flow-generative-models/score-matching-and-tweedie/multivariate-tweedie-score-denoiser-identity.md): the Gaussian denoising mean is another interpretation of the first derivative. The affine support here also uses the second derivative.

## Expansion

- Formalize the affine hull of the initial heat measure from one logarithmic heat jet.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.4, (3.2.20)–(3.2.24), printed pp. 111–112, for the Euclidean Gaussian heat kernel $K_t$ with diffusivity $k$ and the convolution formula for the heat evolution of an initial function.

- B. Efron, *Tweedie’s formula and selection bias*, J. Amer. Statist. Assoc. 106 (2011), 1602–1614, §2, (2.4)–(2.8), gives the scalar posterior mean and variance identities, allowing priors with atoms. C. Meng, Y. Song, W. Li and S. Ermon, *Estimating High Order Gradients of the Data Distribution by Denoising*, NeurIPS 2021, (4), p. 3 and Theorem 1, (9), p. 4 of arXiv:2111.04726v1, gives the multivariate identities for a prior density. Subtracting the outer product of the mean gives the covariance identity. The affine-hull recovery for finite measures, the rank invariance and the example distinguishing supports are derived here.
