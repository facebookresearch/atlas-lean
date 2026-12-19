# Global stability via RLF and LaSalle's principle

This page is about biochemical interaction networks that admit a non-strict robust Lyapunov function. It asks what such a function, together with a LaSalle-type condition, implies about the long-time behavior of their trajectories.

**Setting.** A biochemical interaction network (BIN) has species $X_1,\dots,X_n$, reactions $\mathcal R_1,\dots,\mathcal R_\nu$ and stoichiometry matrix $\Gamma \in \mathbb R^{n\times\nu}$. The entry $\Gamma_{ij}$ is the net number of molecules of $X_i$ that $\mathcal R_j$ produces. Its dynamics are

$$\dot x = \Gamma R(x), \qquad x \in \mathbb R^n_{\ge 0},$$

where $x_i$ is the concentration of $X_i$ and the rates are only assumed to be **admissible**: each $R_j$ is $C^1$, vanishes when one of its reactants is absent, and is non-decreasing in each reactant (strictly increasing on the positive orthant), and independent of non-reactants. No functional form (mass action, Michaelis–Menten, Hill, ...) is fixed. A locally Lipschitz $V : \mathbb R^n \to \mathbb R_{\ge 0}$ is a **robust Lyapunov function (RLF)** if $V(x) = 0 \iff \Gamma R(x) = 0$, and its Dini derivative along trajectories, $\dot V(x) = \limsup_{h \to 0^+} \bigl(V(x + h\Gamma R(x)) - V(x)\bigr)/h$, is $\le 0$ for every admissible rate vector $R$.

The **steady-state set** is $\{x \in \mathbb R^n_{\ge 0} : \Gamma R(x) = 0\}$. The **stoichiometric class** of a state $x_\circ$ is $\mathscr C_{x_\circ} = (\{x_\circ\} + \operatorname{Im}\Gamma) \cap \mathbb R^n_{\ge 0}$, and it is forward invariant. A steady state is **isolated in its stoichiometric class** if some neighborhood of it contains no other steady state of that class. It is **globally asymptotically stable in its class** if it is Lyapunov stable and every trajectory starting in its class converges to it. A network with RLF $V$ **satisfies LaSalle's invariance principle** if this holds: every bounded solution $\tilde x(t)$ with $\dot V(\tilde x(t)) = 0$ for all $t \ge 0$ has $V(\tilde x(t)) = 0$ for all $t \ge 0$.

**Theorem.** Let a BIN admit an RLF $V$. If such a network also satisfies LaSalle's invariance principle, every bounded trajectory converges to the steady-state set. If moreover a steady state is isolated in its stoichiometric class and all trajectories are bounded, that steady state is globally asymptotically stable in its class, for all admissible kinetics at once.

## Sources

- M. Ali Al-Radhawi, "Graphical characterizations of robust stability in biological interaction networks", arXiv (2023). Theorem 9, parts 1–2 (Section 4.1, Global stability). <https://doi.org/10.48550/arXiv.2302.05090>. Published version: Mathematics of Control, Signals, and Systems 35(3) (2023), 585–617, <https://doi.org/10.1007/s00498-023-00350-9>; the locator refers to the arXiv version.
