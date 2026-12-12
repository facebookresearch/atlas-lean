# The affine hull of the initial heat measure from derivatives at one point

Fix $k>0$. Let $\mu$ be a nonzero finite positive Borel measure on $\mathbb R^n$, $n\ge1$. No first or second moment condition on $\mu$ is required. Its free heat evolution at time $t>0$ is

$$
 u(x,t)=\int K_t(x-y)\,d\mu(y),\qquad K_t(z)=(4\pi kt)^{-n/2}\exp(-|z|^2/(4kt)).
$$

At any one known point and positive time set $s=2kt$, $m=x+s\nabla_x\log u(x,t)$ and $C=sI+s^2\nabla_x^2\log u(x,t)$. The affine hull of the initial support is exactly

$$
 \operatorname{aff}(\operatorname{supp}\mu)=m+\operatorname{ran} C.
$$

More precisely, $m$ and $C$ are the mean and covariance of the probability measure $K_t(x-y)\,d\mu(y)/u(x,t)$. Thus $C$ is positive semidefinite, and its rank is the dimension of the initial affine hull, independent of the observation point and time. This identifies the smallest affine subspace carrying all the initial mass, not the support set itself.

## Depends on

- [Fundamental solution of the heat equation](../heat-equation/heat-kernel.md): positive-time convolution uses diffusivity $k$, hence the coordinate Gaussian variance $s=2kt$ rather than $kt$.
- [Hessian matrix](../../real-functions/multivariable-calculus/hessian-matrix/hessian-matrix.md): the derivatives in $m,C$ are spatial. The time and diffusivity are known, and $\operatorname{ran}C$ denotes the image of the resulting symmetric matrix.
- [Covariance matrix](../../../Probability/high-dimensional-probability/isotropic-constant-of-log-concave-laws/covariance-matrix.md): all moments in the statement are taken after weighting by the heat kernel and normalizing to total mass one.
- [Orthogonal complement in a Hilbert space](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-complement.md): an affine subspace $a+V$ is specified by the linear equations $v\cdot(y-a)=0$ for $v\in V^\perp$. The support comprises the points whose every open ball has positive mass; in Euclidean space its complement is null by the countable base.

## Proof depends on

- [The heat kernel is positive](../heat-equation/heat-kernel-pos.md): the weight is strictly positive everywhere, so the tilted and original measures have exactly the same null sets. For fixed $x,t$, the Gaussian times any polynomial in $y$ is bounded, giving all tilted moments even for a heavy-tailed initial measure.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on a bounded neighborhood of $x$, each of the first two spatial kernel derivatives has a uniform bound in $y$, integrable against the finite measure. Differentiation by difference quotients is therefore valid. The first derivative multiplies the kernel by $(y_i-x_i)/s$, and the second by $(y_i-x_i)(y_j-x_j)/s^2-\delta_{ij}/s$. Divide by $u$ and subtract the outer product of the log gradients in the Hessian formula. The two identities give $m=\mathbb E[Y]$ and $C=\mathbb E[(Y-m)(Y-m)^\mathsf T]$ under the tilted measure.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for each vector $v$, $v^\mathsf TCv=\mathbb E[(v\cdot(Y-m))^2]$. It vanishes exactly when this scalar is zero almost surely; then $Cv=0$ as each cross pairing vanishes by Cauchy–Schwarz. Taking a finite basis of the kernel shows that $Y\in m+(\ker C)^\perp=m+\operatorname{ran}C$ almost surely. Conversely, if $a+V$ carries all the mass, every normal component of $Y$ equals the same component of $a$ almost surely under the tilt. Hence $m\in a+V$ and $V^\perp\subset\ker C$, so $m+\operatorname{ran}C\subset a+V$. All these affine subspaces are closed, and a closed subspace translate carries full mass exactly when it contains the support. To see why the initial support set need not be recovered, at $x=0$ take two tilted laws on the line: equiprobable $-1,1$, or mass $1/2$ at zero and $1/4$ at each of $\pm\sqrt2$. Both have mean zero and variance one. Dividing each atomic weight by $K_t(-y)$ gives finite positive initial data with identical $u=1$, gradient and Hessian at this observation but different supports.

## Related topics

- [Multivariate Tweedie formula for general priors](../../../ComputerScience/machine-learning/diffusion-and-flow-generative-models/score-matching-and-tweedie/multivariate-tweedie-score-denoiser-identity.md): the Gaussian denoising mean is another interpretation of the first derivative. The affine support here also uses the second derivative.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=121), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.4, (3.2.20)–(3.2.24), printed pp. 111–112. Ivrii gives the product and Euclidean Gaussian heat kernels and convolution with initial functions. The finite-measure version, the normalized derivative identities and recovery of the affine hull from them are deductions here.
