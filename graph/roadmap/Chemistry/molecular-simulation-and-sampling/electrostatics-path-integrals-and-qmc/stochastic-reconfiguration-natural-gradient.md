# Stochastic Reconfiguration as Projected Imaginary-Time Evolution

The stochastic reconfiguration update $S\,\delta\theta=-\tau f$ is the least-squares projection of the imaginary-time step $(1-\tau\hat H)\Psi_\theta$ onto the tangent space of the variational manifold. Equivalently, it is natural-gradient descent of the energy in the Fubini-Study metric $S$.

Let $\mathcal{H}$ be a complex Hilbert space, let $\hat H$ be a bounded self-adjoint operator on $\mathcal{H}$ (for example a finite-dimensional many-body Hamiltonian in a fixed basis), and let $\theta\mapsto\Psi_\theta$ be a $C^1$ map from an open set $\Theta\subseteq\mathbb{R}^K$ (or $\mathbb{C}^K$, with holomorphic dependence) to $\mathcal{H}\setminus\{0\}$. Write $\langle X\rangle=\langle\Psi_\theta,X\Psi_\theta\rangle/\langle\Psi_\theta,\Psi_\theta\rangle$, $\Psi_k=\partial_{\theta_k}\Psi_\theta$, and $E(\theta)=\langle\hat H\rangle$. In a configuration basis $\{|x\rangle\}$ the log-derivatives $O_k(x)=\Psi_k(x)/\Psi_\theta(x)$ (where $\Psi_\theta(x)\ne0$) and the local energy $E_L(x)=(\hat H\Psi_\theta)(x)/\Psi_\theta(x)$ give the Monte Carlo forms of the quantities below, as averages over $|\Psi_\theta(x)|^2$. Define

$$
S_{kl}=\frac{\langle\Psi_k,\Psi_l\rangle}{\langle\Psi_\theta,\Psi_\theta\rangle}-\frac{\langle\Psi_k,\Psi_\theta\rangle\langle\Psi_\theta,\Psi_l\rangle}{\langle\Psi_\theta,\Psi_\theta\rangle^2},\qquad f_k=\frac{\langle\Psi_k,\hat H\Psi_\theta\rangle}{\langle\Psi_\theta,\Psi_\theta\rangle}-\frac{\langle\Psi_k,\Psi_\theta\rangle}{\langle\Psi_\theta,\Psi_\theta\rangle}E(\theta),
$$

which equal $\langle\overline{O_k}O_l\rangle-\langle\overline{O_k}\rangle\langle O_l\rangle$ and $\langle\overline{O_k}E_L\rangle-\langle\overline{O_k}\rangle\langle E_L\rangle$. Fix $\tau>0$.

**Theorem.** (a) *Projection.* A vector $(\delta\alpha,\delta\theta)\in\mathbb{C}\times\mathbb{C}^K$ minimizes

$$
\Bigl\|\bigl(1-\tau\hat H\bigr)\Psi_\theta-\bigl(1+\delta\alpha\bigr)\Psi_\theta-\sum_{k=1}^K\delta\theta_k\Psi_k\Bigr\|
$$

if and only if $S\,\delta\theta=-\tau f$ and $\delta\alpha=-\tau E(\theta)-\sum_k\delta\theta_k\langle\Psi_\theta,\Psi_k\rangle/\langle\Psi_\theta,\Psi_\theta\rangle$. Such minimizers always exist, and $\delta\theta$ is unique when $S$ is invertible.

(b) *Geometry.* $S$ is Hermitian and positive semidefinite, and it is the pull-back to $\Theta$ of the Fubini-Study metric on the projective space of $\mathcal{H}$ under $\theta\mapsto[\Psi_\theta]$. For real parameters the energy gradient is $\partial_{\theta_k}E=2\operatorname{Re}f_k$.

(c) *Descent.* For real parameters, if $\operatorname{Re}S$ is invertible and $\nabla E(\theta)\ne0$, the update $\delta\theta=-\tau(\operatorname{Re}S)^{-1}\operatorname{Re}f$, the natural-gradient direction with respect to the real metric $\operatorname{Re}S$, satisfies $E(\theta+\delta\theta)<E(\theta)$ for all sufficiently small $\tau>0$.

## Context

Stochastic reconfiguration is the standard optimizer for variational Monte Carlo wave functions, including neural-network quantum states. Its interpretation as projected imaginary-time evolution and as a natural gradient explains its robustness compared with plain gradient descent.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) is a linear least-squares problem in the span of $\Psi_\theta,\Psi_1,\dots,\Psi_K$. The normal equations against $\Psi_\theta$ determine $\delta\alpha$; substituting into the normal equations against $\Psi_k$ eliminates the component along $\Psi_\theta$ and leaves the projected Gram system $S\,\delta\theta=-\tau f$, whose consistency follows because $-\tau f$ lies in the range of $S$. For (b), $S$ is the Gram matrix of the vectors $\Psi_k$ projected orthogonally to $\Psi_\theta$ and normalized, which is the coordinate expression of the Fubini-Study metric. Differentiating the Rayleigh quotient gives the gradient formula. Part (c) follows from $\frac{d}{d\tau}E(\theta-\tau(\operatorname{Re}S)^{-1}\operatorname{Re}f)|_{\tau=0}=-2(\operatorname{Re}f)^{\mathsf T}(\operatorname{Re}S)^{-1}\operatorname{Re}f<0$, since $\operatorname{Re}S$ is real symmetric positive definite. Prerequisites: least-squares normal equations in Hilbert spaces with the range characterization of consistency, the Fubini-Study metric on projective space, and derivatives of Rayleigh quotients.

## Sources

- S. Sorella, Green function Monte Carlo with stochastic reconfiguration, Phys. Rev. Lett. 80 (1998) 4558-4561. [doi:10.1103/PhysRevLett.80.4558](https://doi.org/10.1103/PhysRevLett.80.4558)
- F. Becca, S. Sorella, Quantum Monte Carlo Approaches for Correlated Systems, Cambridge University Press (2017). [doi:10.1017/9781316417041](https://doi.org/10.1017/9781316417041)
