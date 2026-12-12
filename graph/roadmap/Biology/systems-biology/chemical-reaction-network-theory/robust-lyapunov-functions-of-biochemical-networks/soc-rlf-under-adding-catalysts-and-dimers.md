# SoC RLF under adding catalysts and dimers

This page is about networks built from a linear biochemical interaction network by adding catalysts and dimers, which can make them nonlinear. It asks which sum-of-currents (SoC) function certifies their stability for all monotone kinetics.

**Setting.** A biochemical interaction network (BIN) has species $X_1,\dots,X_n$, reactions $\mathcal R_1,\dots,\mathcal R_\nu$ and stoichiometry matrix $\Gamma \in \mathbb R^{n\times\nu}$. The entry $\Gamma_{ij}$ is the net number of molecules of $X_i$ that $\mathcal R_j$ produces. Its dynamics are

$$\dot x = \Gamma R(x), \qquad x \in \mathbb R^n_{\ge 0},$$

where $x_i$ is the concentration of $X_i$ and the rates are only assumed to be **admissible**: each $R_j$ is $C^1$, vanishes when one of its reactants is absent, and is non-decreasing in each reactant (strictly increasing on the positive orthant), and independent of non-reactants. No functional form (mass action, Michaelis–Menten, Hill, ...) is fixed. A locally Lipschitz $V : \mathbb R^n \to \mathbb R_{\ge 0}$ is a **robust Lyapunov function (RLF)** if $V(x) = 0 \iff \Gamma R(x) = 0$, and its Dini derivative along trajectories, $\dot V(x) = \limsup_{h \to 0^+} \bigl(V(x + h\Gamma R(x)) - V(x)\bigr)/h$, is $\le 0$ for every admissible rate vector $R$.

A BIN is **linear** (monomolecular) if each reaction is $X_i \to X_j$, $\emptyset \to X_i$ (constant inflow $u_i \ge 0$) or $X_i \to \emptyset$, with arbitrary strictly increasing $C^1$ rate functions $R_{ij}, R_i$ vanishing at $0$.

An **elementary modification** turns a BIN into a new BIN. Two kinds are used here, and neither adds reactions:
- **Adding a catalyst** for a species $X_i$ adds a species $X_i^-$. It becomes a product of every reaction that has $X_i$ as a reactant, and a reactant of every reaction that has $X_i$ as a product, with the same stoichiometric coefficients.
- **Adding a dimer** for $X_i$ adds a species $X_i^+$. It becomes a reactant of every reaction that has $X_i$ as a reactant, and a product of every reaction that has $X_i$ as a product, with the same coefficients.

In both kinds, all other reactants and products keep their coefficients. When $\tilde{\mathcal N}$ is obtained from a BIN $\mathcal N$ with species set $\mathscr S$, the species of $\tilde{\mathcal N}$ are listed with the $|\mathscr S|$ original species first. Here $\dot x_i$ is the $i$-th component of the right-hand side of the dynamics of $\tilde{\mathcal N}$.

**Theorem.** Let $\mathcal N$ be a linear BIN with species set $\mathscr S$, and let $\tilde{\mathcal N}$ be obtained from it by a finite sequence of elementary modifications. If the modifications are limited to adding a catalyst and adding a dimer, then $V = \sum_{i=1}^{|\mathscr S|} |\dot x_i|$, summed over the **original** species of $\mathcal N$ only, is an RLF for $\tilde{\mathcal N}$, although $\tilde{\mathcal N}$ may be nonlinear.

## Expansion

For catalysts and dimers, the paper shows that the currents of the original species still form a non-expanding $\ell^1$ system. This gives graphical certificates that replace linear-programming searches for piecewise-linear RLFs.

## Sources

- M. Ali Al-Radhawi, "Graphical characterizations of robust stability in biological interaction networks", arXiv (2023). Theorem 4. <https://doi.org/10.48550/arXiv.2302.05090>. Published version: Mathematics of Control, Signals, and Systems 35(3) (2023), 585–617, <https://doi.org/10.1007/s00498-023-00350-9>; the locator refers to the arXiv version.
