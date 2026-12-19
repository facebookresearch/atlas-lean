# Energy stability and boundedness of stabilized ETD schemes for Allen–Cahn

When the discrete diffusion operator $L_h$ is symmetric negative semidefinite and $\kappa \ge L_F$ enforces the maximum bound $|u^n| \le \beta$, stabilized ETD1 monotonically decreases the discrete Ginzburg–Landau energy for every $\Delta t > 0$, while stabilized ETD-RK2 keeps the energy uniformly bounded on $[0, T]$ for $\Delta t \in (0, 1]$.

Let $M \ge 1$, let $L_h \in \mathbb{R}^{M \times M}$ be symmetric negative semidefinite (in an inner product $\langle \cdot, \cdot \rangle_h$ with induced norm $\|\cdot\|_h$, e.g. $L_h = \varepsilon^2 \Delta_h$) generating an $\ell^\infty$-contraction semigroup $\|e^{t L_h}\|_\infty \le 1$ ($t \ge 0$). Let $F \in C^2(\mathbb{R})$ with $f = -F'$ satisfy $f(\beta) \le 0 \le f(-\beta)$, and define the discrete free energy

$$
E_h(u) = -\frac{1}{2} \langle L_h u, u \rangle_h + \langle F(u), \mathbf{1} \rangle_h, \qquad L_F = \max_{|u| \le \beta} |F''(u)|.
$$

For the quartic potential $F(u) = \frac{1}{4}(u^2 - 1)^2$ with $\beta = 1$, $F''(u) = 3 u^2 - 1$ and $L_F = 2$. Suppose $\|u^0\|_\infty \le \beta$ and $\kappa \ge L_F$ (so every iterate obeys $\|u^n\|_\infty \le \beta$ by the discrete maximum bound principle).

**(1) Unconditional energy decrease of stabilized ETD1.** For every time step $\Delta t > 0$ and every $n \ge 0$, the stabilized ETD1 iterate satisfies

$$
E_h(u^{n+1}) \le E_h(u^n).
$$

(In the proof, the operator inequality

$$
\varphi_1(\Delta t L_\kappa)^{-1} \succeq I - \frac{\Delta t}{2} L_\kappa
$$

follows from the scalar bound $\frac{x}{1 - e^{-x}} \ge 1 + \frac{x}{2}$ for all $x > 0$ applied to the positive-definite operator $-\Delta t L_\kappa$.)

**(2) Uniform energy boundedness of stabilized ETD-RK2.** For any finite time horizon $T > 0$ and every time step $\Delta t \in (0, 1]$, there exists a constant $C = C(|\Omega|, T, \kappa) > 0$ independent of $\Delta t$ such that the stabilized ETD-RK2 iterates satisfy the uniform discrete energy bound

$$
E_h(u^n) \le E_h(u^0) + C \qquad \text{for all } n \ge 0 \text{ with } t_n = n \Delta t \le T.
$$

## Depends on

- [Du–Ju–Li–Qiao abstract discrete maximum bound principle for ETD schemes](du-ju-li-qiao-abstract-discrete-mbp-etd.md)
- [Energy dissipation, mass conservation, and well-posedness of Allen–Cahn and Cahn–Hilliard equations](../../../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/allen-cahn-and-cahn-hilliard-energy-dissipation.md)

## Proof depends on

- [Du–Ju–Li–Qiao abstract discrete maximum bound principle for ETD schemes](du-ju-li-qiao-abstract-discrete-mbp-etd.md)

## Sources

- [Q. Du, L. Ju, X. Li and Z. Qiao, *Maximum Principle Preserving Exponential Time Differencing Schemes for the Nonlocal Allen–Cahn Equation*, SIAM J. Numer. Anal. 57(2) (2019), 875–898](https://doi.org/10.1137/18m118236x), Section 5, Theorem 5.1.
- [Q. Du, L. Ju, X. Li and Z. Qiao, *Maximum Bound Principles for a Class of Semilinear Parabolic Equations and Exponential Time-Differencing Schemes*, SIAM Review 63(2) (2021), 317–359](https://doi.org/10.1137/19m1243750), Section 3.3, Proposition 3.6.
