# Tao-Winkler theorem: boundedness of quasilinear Keller-Segel systems with subcritical sensitivity exponent 2/n

Quasilinear Keller–Segel systems are globally bounded when the ratio of chemotactic sensitivity to diffusion grows slower than $u^{2/n}$, the critical exponent separating boundedness from blow-up.

Let $\Omega \subset \mathbb{R}^n$, $n \ge 2$, be a bounded domain with smooth boundary and consider $u_t = \nabla\cdot(D(u)\nabla u) - \nabla\cdot(S(u)\nabla v)$, $v_t = \Delta v - v + u$ with Neumann data, where $D, S \in C^2([0, \infty))$, $D(u) \ge c_D > 0$, $S(0) = 0$, $S \ge 0$, and there are $\alpha < 2/n$ and $K > 0$ with $S(u)/D(u) \le Ku^\alpha$ for $u \ge 1$. Let $u_0 \in C^0(\overline{\Omega})$, $u_0 \ge 0$, and $v_0 \in W^{1,\theta}(\Omega)$, $v_0 \ge 0$, for some $\theta > n$.

**Theorem (Tao–Winkler 2012).** Under the hypotheses above the problem has a global classical solution, and

$$
\sup_{t > 0} \lVert u(t) \rVert_{L^\infty(\Omega)} < \infty .
$$

The exponent $2/n$ is critical: for ratios growing like $u^\alpha$ with $\alpha > 2/n$ there are unbounded solutions in balls. The proof couples estimates of $\int u^p$ and $\int\lvert\nabla v\rvert^{2q}$ and closes them by Gagliardo–Nirenberg interpolation.

## Depends on

None.

## Proof depends on

- [Gagliardo–Nirenberg interpolation inequality](../../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/gagliardo-nirenberg-interpolation-inequality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Structure conditions on diffusion and sensitivity and local existence
2. Coupled integral estimates for u and the gradient of v using the subcritical exponent
3. Moser–Alikakos iteration to uniform bounds

## Sources

- [Y. Tao and M. Winkler, *Boundedness in a quasilinear parabolic–parabolic Keller–Segel system with subcritical sensitivity*, J. Differential Equations 252 (2012), 692-715](https://doi.org/10.1016/j.jde.2011.08.019)
