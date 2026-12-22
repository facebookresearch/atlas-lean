# Lyapunov free-energy dissipation for the Becker–Döring equations

With equilibrium partition coefficients $Q_1 = 1$ and $Q_{\ell+1} = (a_\ell/b_{\ell+1}) Q_\ell$, the discrete free-energy functional $V(c) = \sum_{\ell=1}^\infty c_\ell(\ln(c_\ell/Q_\ell) - 1)$ satisfies the integrated Lyapunov dissipation balance along Becker–Döring trajectories.

**Theorem (Ball–Carr–Penrose Lyapunov balance).** For strictly positive Becker–Döring rates $a_\ell > 0$ ($\ell \ge 1$) and $b_{\ell+1} > 0$ ($\ell \ge 1$), define the **equilibrium partition coefficients** $(Q_\ell)_{\ell \ge 1}$ recursively by

$$
Q_1 = 1, \qquad Q_{\ell+1} = \frac{a_\ell}{b_{\ell+1}}\, Q_\ell > 0 \qquad (\ell \ge 1),
$$

so that $a_\ell Q_1 Q_\ell = b_{\ell+1} Q_{\ell+1}$ for every $\ell \ge 1$, and define the **discrete free-energy functional** and **nonnegative dissipation functional**

$$
V(c) = \sum_{\ell=1}^\infty c_\ell \left( \ln\frac{c_\ell}{Q_\ell} - 1 \right), \qquad D(c) = \sum_{\ell=1}^\infty \bigl(a_\ell c_1 c_\ell - b_{\ell+1} c_{\ell+1}\bigr) \ln\!\left(\frac{a_\ell c_1 c_\ell}{b_{\ell+1} c_{\ell+1}}\right) \ge 0
$$

(with $0 \ln 0 = 0$). Assume $a_\ell = O(\ell / \ln \ell)$ ($\ell \ge 2$), $b_\ell = O(\ell / \ln \ell)$ ($\ell \ge 2$), $\sup_{\ell \ge 1} \ell^{-1} |\ln Q_\ell| < \infty$, and $\sup_{\ell \ge 1} |\ln(Q_{\ell+1}/Q_\ell)| < \infty$. Let $c \colon [0, T) \to X^+$ ($0 < T \le \infty$) be any nontrivial ($c_m(0) > 0$ for some $m \ge 1$) solution with $V(c(0)) < \infty$. Then $c_\ell(t) > 0$ for all $\ell \ge 1$ and $t \in (0, T)$, and for every $t \in [0, T)$ the integrated **Lyapunov dissipation identity** holds:

$$
V\bigl(c(t)\bigr) + \int_0^t D\bigl(c(s)\bigr)\, ds = V\bigl(c(0)\bigr).
$$

## Depends on

- [Becker–Döring cluster-size coagulation-fragmentation equations](becker-doring-cluster-equations.md)
- [Global existence and mass conservation for the Becker–Döring equations](becker-doring-mass-conservation-and-global-existence.md)

## Proof depends on

- [Becker–Döring cluster-size coagulation-fragmentation equations](becker-doring-cluster-equations.md)
- [Global existence and mass conservation for the Becker–Döring equations](becker-doring-mass-conservation-and-global-existence.md)

## Sources

- J. M. Ball, J. Carr, and O. Penrose, "The Becker–Döring cluster equations: basic properties and asymptotic behaviour of solutions", *Communications in Mathematical Physics* 104 (1986), 657–692, Section 4, Theorems 4.7–4.8 and Eqs. (4.21)–(4.22), [doi:10.1007/BF01211070](https://doi.org/10.1007/BF01211070).
