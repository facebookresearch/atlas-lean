# Agmon's exponential decay theorem for bound states

Every $L^2$ eigenfunction $\psi$ of a Schrödinger operator $H = -\Delta + V$ with eigenvalue $E$ strictly below $\inf \sigma_{\mathrm{ess}}(H)$ decays exponentially in $L^2$ at the rate governed by the Agmon distance $\rho_E$.

Let $d \ge 1$ and let $H = -\Delta + V$ be a semibounded self-adjoint Schrödinger operator on $L^2(\mathbb{R}^d)$ whose potential $V = V_+ - V_-$ has $V_+ \in L^1_{\mathrm{loc}}(\mathbb{R}^d)$ and $V_-$ infinitesimally form-bounded with respect to $-\Delta$. Fix an energy $E < \Sigma = \inf \sigma_{\mathrm{ess}}(H)$, and let $\rho_E(x) = \rho_E(x, 0)$ be the Agmon distance associated with a continuous nonnegative minorant $W(x)$ satisfying $V(x) - E \ge W(x)$ outside a compact ball $B_{R_0}(0)$ (when $V$ is continuous, $W = (V - E)_+$).

**Theorem (Agmon 1982).** Let $\psi \in Q(H)$ be a weak eigenfunction of $H$ with eigenvalue $E < \Sigma$, meaning

$$
\langle \nabla \varphi, \nabla \psi \rangle + \langle \varphi, V\psi \rangle = E\langle \varphi, \psi \rangle \qquad \text{for all } \varphi \in C_c^\infty(\mathbb{R}^d).
$$

Then for every $0 < \alpha < 1$, both $e^{\alpha \rho_E} \psi$ and $e^{\alpha \rho_E} \nabla\psi$ belong to $L^2(\mathbb{R}^d)$:

$$
\int_{\mathbb{R}^d} e^{2\alpha \rho_E(x)}\!\left(|\psi(x)|^2 + |\nabla \psi(x)|^2\right) dx < \infty.
$$

**Special case (decaying potentials).** If $V(x) \to 0$ as $|x| \to \infty$ (so $\Sigma = 0$) and $E = -\kappa^2 < 0$ ($\kappa > 0$), then $\rho_E(x) \sim \kappa |x|$ at infinity, so $e^{\alpha \kappa |x|} \psi \in L^2(\mathbb{R}^d)$ for every $0 < \alpha < 1$. The proof applies the Agmon–Lithner energy identity to bounded Lipschitz approximations $f_R$ of $\alpha \rho_E$ with $|\nabla f_R|^2 \le \alpha^2 W$ outside $B_{R_0}(0)$.

## Depends on

- [Agmon energy metric and geodesic distance](agmon-energy-metric-and-distance.md)
- [Persson's theorem for the bottom of the essential spectrum](persson-essential-spectrum-formula.md)

## Proof depends on

- [Agmon energy metric and geodesic distance](agmon-energy-metric-and-distance.md)
- [Persson's theorem for the bottom of the essential spectrum](persson-essential-spectrum-formula.md)

## Sources

- S. Agmon, *Lectures on Exponential Decay of Solutions of Second-Order Elliptic Equations: Bounds on Eigenfunctions of N-Body Schrödinger Operators*, Mathematical Notes 29, Princeton University Press, 1982. https://doi.org/10.1515/9781400853076, Chapter 4, Theorem 4.1, and Chapter 5, Theorem 5.1 (exponential $L^2$ and pointwise decay of Schrödinger eigenfunctions).
- P. D. Hislop and I. M. Sigal, *Introduction to Spectral Theory: With Applications to Schrödinger Operators*, Applied Mathematical Sciences 113, Springer, 1996. https://doi.org/10.1007/978-1-4612-0741-2, Chapter 3, §3.1, Theorem 3.4 (Agmon exponential decay estimate for bound states below the essential spectrum).
