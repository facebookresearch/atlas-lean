# Agmon energy metric and geodesic distance

For an energy $E < \inf \sigma_{\mathrm{ess}}(H)$ and a continuous nonnegative minorant $W$ of $V - E$ outside a ball, the Agmon metric $W(x)\,|dx|^2$ defines a locally Lipschitz tunneling distance obeying $|\nabla \rho_E|^2 \le W$ a.e.

Let $d \ge 1$, let $H = -\Delta + V$ be a semibounded self-adjoint Schrödinger operator on $L^2(\mathbb{R}^d)$ with essential-spectrum bottom $\Sigma(H) = \inf \sigma_{\mathrm{ess}}(H)$, and fix an energy $E < \Sigma(H)$. Let $W : \mathbb{R}^d \to [0, \infty)$ be a continuous nonnegative function satisfying $V(x) - E \ge W(x)$ almost everywhere outside some compact ball $\overline{B_{R_0}(0)}$ (when $V$ is continuous, one takes $W(x) = (V(x) - E)_+$).

The **Agmon metric** associated with $W$ is the degenerate Riemannian metric $ds_E^2 = W(x)\,|dx|^2$ on $\mathbb{R}^d$. The **Agmon distance** between points $x, y \in \mathbb{R}^d$ is

$$
\rho_E(x, y) = \inf_{\gamma} \int_0^1 \sqrt{W(\gamma(t))}\,|\gamma'(t)|\,dt,
$$

where the infimum runs over piecewise $C^1$ curves $\gamma : [0, 1] \to \mathbb{R}^d$ with $\gamma(0) = x$ and $\gamma(1) = y$.

Because $W$ is continuous and hence locally bounded, the distance-to-origin function $x \mapsto \rho_E(x, 0)$ is a locally Lipschitz pseudometric distance satisfying $|\rho_E(x, 0) - \rho_E(y, 0)| \le \rho_E(x, y)$ and the eikonal inequality $|\nabla \rho_E(x, 0)|^2 \le W(x)$ almost everywhere on $\mathbb{R}^d$.

## Depends on

- [Persson's theorem for the bottom of the essential spectrum](persson-essential-spectrum-formula.md)

## Proof depends on

None.

## Sources

- S. Agmon, *Lectures on Exponential Decay of Solutions of Second-Order Elliptic Equations: Bounds on Eigenfunctions of N-Body Schrödinger Operators*, Mathematical Notes 29, Princeton University Press, 1982. https://doi.org/10.1515/9781400853076, Chapters 1–2, Theorem 1.5 (Agmon metric, distance function, and eikonal inequality).
- P. D. Hislop and I. M. Sigal, *Introduction to Spectral Theory: With Applications to Schrödinger Operators*, Applied Mathematical Sciences 113, Springer, 1996. https://doi.org/10.1007/978-1-4612-0741-2, Chapter 3, §3.1 (Agmon metric and geodesic tunneling distance).
