# Spectral filter regularization and qualification

A spectral regularization method constructs bounded linear approximations $R_\alpha = g_\alpha(T^* T) T^*$ on complex Hilbert spaces from a family of piecewise-continuous filter functions $g_\alpha : (0, \|T\|^2] \to \mathbb{R}$ approximating $\lambda \mapsto \lambda^{-1}$, with accuracy governed by its qualification $\nu_0$.

Let $T : H_1 \to H_2$ be a nonzero bounded linear operator between complex Hilbert spaces (real Hilbert spaces pass to the complex setting by complexification, and compact real operators act directly through their discrete singular system), and set $M := \|T\|^2 > 0$. A family of piecewise-continuous functions $g_\alpha : (0, M] \to \mathbb{R}$ ($\alpha > 0$) is a **spectral filter family** if:

1. $\lim_{\alpha \to 0^+} g_\alpha(\lambda) = \lambda^{-1}$ for every $\lambda \in (0, M]$;
2. there exists a constant $C_0 < \infty$ independent of $\alpha$ and $\lambda$ such that $|\lambda g_\alpha(\lambda)| \le C_0$ for all $\lambda \in (0, M]$ and $\alpha > 0$;
3. there exists a stability constant $\gamma > 0$ independent of $\alpha$ such that $\sup_{\lambda \in (0, M]} \sqrt{\lambda}\,|g_\alpha(\lambda)| \le \gamma \alpha^{-1/2}$ for all $\alpha > 0$.

Via the Borel functional calculus for the bounded self-adjoint positive operator $T^* T$, the associated **spectral regularization operator** is $R_\alpha := g_\alpha(T^* T) T^* \in \mathcal{B}(H_2, H_1)$ (which for compact $T$ with singular system $(s_n, u_n, v_n)$ acts as $R_\alpha y = \sum_n s_n g_\alpha(s_n^2) \langle y, u_n \rangle v_n$), with **residual filter function** $r_\alpha(\lambda) := 1 - \lambda g_\alpha(\lambda)$.

The **qualification** $\nu_0 \in (0, \infty]$ of the filter family is the supremum of all $\mu > 0$ for which there exists a constant $\omega_\mu < \infty$ independent of $\alpha$ such that

$$
\sup_{\lambda \in (0, M]} \lambda^\mu |r_\alpha(\lambda)| \le \omega_\mu \alpha^\mu \qquad (\alpha > 0).
$$

Standard examples include Tikhonov regularization $g_\alpha(\lambda) = (\lambda + \alpha)^{-1}$ ($\nu_0 = 1$), truncated singular value expansion $g_\alpha(\lambda) = \lambda^{-1} \mathbf{1}_{\lambda \ge \alpha}$ ($\nu_0 = \infty$), and Landweber iteration with $\alpha = 1/k$ ($\nu_0 = \infty$).

## Depends on

- [Linear regularization method and parameter choice rule](linear-regularization-method.md)
- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)

## Proof depends on

- [Spectral theorem for bounded self-adjoint operators, multiplication form](../../../spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md)

## Sources

- H. W. Engl, M. Hanke, and A. Neubauer, [*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Springer, 1996: Sections 4.1–4.2.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 2.
