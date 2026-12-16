# Fourier–Taylor invariance equation for the stable manifold of a periodic orbit

A chart on a cylinder that starts at a hyperbolic periodic orbit, is tangent there to the Floquet stable bundle, and solves a first-order partial differential equation (linear in the derivatives of the chart, nonlinear through the vector field) carries a linear model flow to the flow of the vector field, so every point of its image converges to the orbit with an asymptotic phase.

**Setting.** Let $f : \mathbb{R}^d \to \mathbb{R}^d$ be real analytic, and assume, as the source does, that its flow $\varphi(x, t)$ is defined for all $x \in \mathbb{R}^d$ and $t \ge 0$. Let $\gamma$ be a periodic solution of $\dot x = f(x)$ with minimal period $\tau > 0$ and orbit $\Gamma = \{\gamma(t) : t \in [0, \tau]\}$. Let $\Phi$ be the solution of the variational equation $\dot\Phi = Df(\gamma(t))\Phi$, $\Phi(0) = I$. The monodromy matrix $\Phi(\tau)$ always has the eigenvalue $1$, with eigenvector $\dot\gamma(0) = f(\gamma(0)) \ne 0$; assume $\Gamma$ is hyperbolic in the transverse sense: this Floquet multiplier $1$ is algebraically simple and no other eigenvalue of $\Phi(\tau)$ lies on the unit circle. Take a real Floquet normal form $\Phi(t) = Q(t)e^{Rt}$, with $Q$ real, invertible and $2\tau$-periodic and $R$ a real constant matrix. Assume that $R$ is diagonalizable and that its eigenvalues with negative real part are real and distinct, $\lambda_{d_m} < \dots < \lambda_1 < 0$, with eigenvectors $w_1, \dots, w_{d_m}$; put $w_i(\theta) = Q(\theta)w_i$ and $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_{d_m})$.

Let $\mathbb{T}_{2\tau} = \mathbb{R}/2\tau\mathbb{Z}$, let $\nu > 0$, $B_\nu = \{\sigma \in \mathbb{R}^{d_m} : \max_i |\sigma_i| \le \nu\}$, and let $C_{2\tau,\nu} = \mathbb{T}_{2\tau} \times B_\nu$ be the parameter cylinder; its interior is $\mathbb{T}_{2\tau} \times \{\max_i |\sigma_i| < \nu\}$.

**Statement.** Let $P : C_{2\tau,\nu} \to \mathbb{R}^d$ be continuous, with

$$P(\theta, 0) = \gamma(\theta) \quad \text{and} \quad \frac{\partial P}{\partial\sigma_i}(\theta, 0) = w_i(\theta) \qquad \text{for all } \theta \in \mathbb{T}_{2\tau}, \ 1 \le i \le d_m,$$

(in particular $P$ is differentiable on the circle $\sigma = 0$), and suppose $P$ is differentiable on the interior of $C_{2\tau,\nu}$ and solves there the invariance equation, a first-order partial differential equation for $P$ that is nonlinear through $f(P)$:

$$\frac{\partial P}{\partial\theta}(\theta, \sigma) + \sum_{i=1}^{d_m}\lambda_i\sigma_i\,\frac{\partial P}{\partial\sigma_i}(\theta, \sigma) = f\big(P(\theta, \sigma)\big).$$

Then:

1. (Semiconjugacy.) For all $(\theta, \sigma) \in C_{2\tau,\nu}$ and $t \ge 0$,

$$\varphi\big(P(\theta, \sigma), t\big) = P\big(\theta + t, e^{\Lambda t}\sigma\big);$$

2. (Asymptotic phase.) $\|\varphi(P(\theta, \sigma), t) - \gamma(\theta + t)\| \to 0$ as $t \to \infty$, for every $(\theta, \sigma) \in C_{2\tau,\nu}$.

Thus the image of $P$ is forward invariant, contains $\Gamma$, and consists of points whose forward orbits converge to $\Gamma$; the asymptotic phase of $P(\theta, \sigma)$ is $\theta$ modulo the period $\tau$ of $\gamma$. No injectivity of $P$ is asserted: the model cylinder has circumference $2\tau$ while $\Gamma$ has period $\tau$, and the chart need not be one-to-one. Local unstable manifolds are obtained by reversing time. In the source the chart is computed as a Fourier–Taylor series $P(\theta, \sigma) = \sum_{\alpha \in \mathbb{N}^{d_m}}\sum_{k \in \mathbb{Z}} a_{\alpha,k}\, e^{\pi i k\theta/\tau}\sigma^\alpha$, Fourier in the $2\tau$-periodic angle and Taylor in $\sigma$; see [Floquet reduction of the homological equations of a periodic orbit](floquet-reduction-of-periodic-orbit-homological-equations.md).

## Depends on

- [Monodromy matrix, Floquet multipliers and Floquet exponents](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): the monodromy matrix $\Phi(\tau)$ and its multipliers, for the system $\dot y = Df(\gamma(t))y$.
- [Real Floquet factorization with twice the period](../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/real-floquet-factorization-with-twice-the-period.md): the real normal form $\Phi(t) = Q(t)e^{Rt}$ with $Q$ of period $2\tau$.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md): uniqueness of solutions of $\dot x = f(x)$, used to identify $t \mapsto P(\theta + t, e^{\Lambda t}\sigma)$ with the flow.

## Sources

- R. Castelli, J.-P. Lessard and J. D. Mireles James, *Parameterization of invariant manifolds for periodic orbits (I): Efficient numerics via the Floquet normal form*, SIAM J. Appl. Dyn. Syst. 14(1) (2015), 132–167, §2.1, the variational equation (1) and the real Floquet normal form (2)–(3), and §2.2, the standing assumptions, the model flow (5)–(6), Definition 2.4 with the conjugacy (7), the limit (8), and Theorem 2.6 with its proof of the conjugacy relation and the limit; §2.3, the Fourier–Taylor series (16); §2.4, Remark 2.16, on how the $2\tau$-periodic chart relates to orientability of the stable bundle; §2.1, Remark 2.2, for the multipliers and the dimension of the stable manifold; numbering as in the authors' manuscript dated 27 May 2014.
- R. Castelli, J.-P. Lessard and J. D. Mireles James, *Parameterization of invariant manifolds for periodic orbits (II): A posteriori analysis and computer assisted error bounds*, J. Dyn. Diff. Equat. 30 (2018), 1525–1581, DOI 10.1007/s10884-017-9609-z, §1.1, Claim 1, p. 1530, which restates the conjugacy for complex analytic solutions and refers to Theorem 2.6 of part (I) for its proof.
