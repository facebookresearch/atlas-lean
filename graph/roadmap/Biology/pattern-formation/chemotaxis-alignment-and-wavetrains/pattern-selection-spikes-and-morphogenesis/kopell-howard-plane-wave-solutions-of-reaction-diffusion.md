# Kopell-Howard theorem on plane-wave (wavetrain) solutions of oscillatory reaction-diffusion systems

For $\lambda$–$\omega$ reaction–diffusion systems, a wavevector $k$ gives an explicit plane wave of amplitude $R$ and frequency $\omega(R)$ exactly when $\lambda(R) = \lvert k\rvert^2$; if $\lambda$ decreases strictly from $\lambda(0) > 0$ to negative values, there is one such wave for every $\lvert k\rvert^2 < \lambda(0)$.

Let $n \ge 1$ and $\lambda, \omega \in C^1([0, \infty))$ real-valued. Writing $z = u + iv$, the $\lambda$–$\omega$ system $u_t = \Delta u + \lambda(r)u - \omega(r)v$, $v_t = \Delta v + \omega(r)u + \lambda(r)v$ with $r = \sqrt{u^2 + v^2}$ reads $z_t = \Delta z + \left( \lambda(\lvert z\rvert) + i\omega(\lvert z\rvert) \right) z$ on $\mathbb{R} \times \mathbb{R}^n$. Fix $k \in \mathbb{R}^n$ and $R > 0$.

**Theorem (Kopell–Howard 1973).** Under the hypotheses above the function $z(t, x) = R\,e^{i(\Omega t - k\cdot x)}$ with $\Omega \in \mathbb{R}$ solves the system if and only if

$$
\lambda(R) = \lvert k \rvert^2 \qquad \text{and} \qquad \Omega = \omega(R) .
$$

Indeed $z_t = i\Omega z$ and $\Delta z = -\lvert k\rvert^2 z$, while $\lvert z\rvert = R$. If moreover $\lambda(0) > 0$, $\lambda$ is strictly decreasing and $\lambda(r) < 0$ for large $r$, then for each $k$ with $\lvert k\rvert^2 < \lambda(0)$ there is exactly one $R(k) > 0$ with $\lambda(R(k)) = \lvert k\rvert^2$, by continuity and strict monotonicity, giving a family of plane waves with dispersion relation $\Omega(k) = \omega(R(k))$. For $k = 0$ the solution is spatially uniform: a uniform oscillation if $\omega(R(0)) \ne 0$ and a uniform equilibrium if $\omega(R(0)) = 0$.

## Depends on

None.

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The $\lambda$–$\omega$ class of oscillatory reaction–diffusion systems in complex form
2. Plane-wave ansatz, the amplitude condition and the dispersion relation
3. Existence and uniqueness of the amplitude for each admissible wavenumber under the monotonicity and sign hypotheses

## Sources

- [N. Kopell and L. N. Howard, *Plane Wave Solutions to Reaction-Diffusion Equations*, Stud. Appl. Math. 52 (1973), 291-328](https://doi.org/10.1002/sapm1973524291)
