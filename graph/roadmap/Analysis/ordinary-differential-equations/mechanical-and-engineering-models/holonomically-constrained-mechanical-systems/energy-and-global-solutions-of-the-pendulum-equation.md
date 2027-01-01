# Energy and global solutions of the pendulum equation

For all real $\theta_0,\omega_0$ and $s_0$ the equation $\theta''+\sin\theta=0$ has exactly one twice continuously differentiable solution $\theta\colon\mathbb R\to\mathbb R$ with $\theta(s_0)=\theta_0$ and $\theta'(s_0)=\omega_0$, defined for all real $s$. Along every solution on an interval, the energy

$$
E=\tfrac12(\theta')^2+1-\cos\theta
$$

is constant. If $\theta$ is a solution, so are $s\mapsto\theta(s-s_1)$, $\theta+2\pi j$ for integers $j$, $-\theta$ and $s\mapsto\theta(-s)$.

## Depends on

None.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md)
- [Global existence and uniqueness for globally Lipschitz ODEs](../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md), for the system $(\theta,\omega)'=(\omega,-\sin\theta)$, which is globally Lipschitz, as $|\sin x-\sin y|\le|x-y|$ (`Real.abs_sin_sub_sin_le` in Mathlib)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
