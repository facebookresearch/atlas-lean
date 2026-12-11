# SoC RLF for linear biochemical networks

This page is about linear (monomolecular) biochemical interaction networks whose rate functions are known only to be monotone. It asks whether one function, the sum-of-currents (SoC) function, certifies their stability for every such choice of kinetics.

**Setting.** A biochemical interaction network (BIN) has species $X_1,\dots,X_n$, reactions $\mathcal R_1,\dots,\mathcal R_\nu$ and stoichiometry matrix $\Gamma \in \mathbb R^{n\times\nu}$. The entry $\Gamma_{ij}$ is the net number of molecules of $X_i$ that $\mathcal R_j$ produces. Its dynamics are

$$\dot x = \Gamma R(x), \qquad x \in \mathbb R^n_{\ge 0},$$

where $x_i$ is the concentration of $X_i$ and the rates are only assumed to be **admissible**: each $R_j$ is $C^1$, vanishes when one of its reactants is absent, and is non-decreasing in each reactant (strictly increasing on the positive orthant), and independent of non-reactants. No functional form (mass action, Michaelis–Menten, Hill, ...) is fixed. A locally Lipschitz $V : \mathbb R^n \to \mathbb R_{\ge 0}$ is a **robust Lyapunov function (RLF)** if $V(x) = 0 \iff \Gamma R(x) = 0$, and its Dini derivative along trajectories, $\dot V(x) = \limsup_{h \to 0^+} \bigl(V(x + h\Gamma R(x)) - V(x)\bigr)/h$, is $\le 0$ for every admissible rate vector $R$.

A BIN is **linear** (monomolecular) if each reaction is $X_i \to X_j$ (rate $R_{ij}(x_i)$), $\emptyset \to X_i$ (constant inflow $u_i \ge 0$) or $X_i \to \emptyset$ (rate $R_i(x_i)$), with arbitrary strictly increasing $C^1$ rate functions $R_{ij}, R_i$ vanishing at $0$. A rate is $0$ when its reaction is absent.

**Theorem.** For every linear BIN and every admissible choice of rates, the **sum-of-currents** function

$$V(x) = \|\dot x\|_1 = \sum_{i=1}^n \Bigl|\, \sum_{j\ne i}\bigl(R_{ji}(x_j) - R_{ij}(x_i)\bigr) + u_i - R_i(x_i) \Bigr|$$

is an RLF.

## Expansion

For a linear network, $\dot x$ itself satisfies the linear time-varying system $\ddot x = J(t)\dot x$, where $J = \Gamma\,\partial R/\partial x$ is a compartmental (Metzler, column-diagonally-dominant) matrix whatever the admissible rates. The $\ell^1$ norm is non-increasing under compartmental flows, so $\|\dot x\|_1$ cannot grow.

## Sources

- M. Ali Al-Radhawi, "Graphical characterizations of robust stability in biological interaction networks", arXiv (2023). Theorem 1. <https://doi.org/10.48550/arXiv.2302.05090>. Published version: Mathematics of Control, Signals, and Systems 35(3) (2023), 585–617, <https://doi.org/10.1007/s00498-023-00350-9>; the locator refers to the arXiv version.
