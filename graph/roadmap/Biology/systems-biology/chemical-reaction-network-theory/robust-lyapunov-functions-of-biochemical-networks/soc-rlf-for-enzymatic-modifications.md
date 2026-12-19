# SoC RLF for enzymatic modifications

This page is about networks built from a linear biochemical interaction network by replacing each conversion with an enzymatic mechanism that has an enzyme and an intermediate complex. It asks which sum-of-currents (SoC) function certifies their stability for all monotone kinetics.

**Setting.** A biochemical interaction network (BIN) has species $X_1,\dots,X_n$, reactions $\mathcal R_1,\dots,\mathcal R_\nu$ and stoichiometry matrix $\Gamma \in \mathbb R^{n\times\nu}$. The entry $\Gamma_{ij}$ is the net number of molecules of $X_i$ that $\mathcal R_j$ produces. Its dynamics are

$$\dot x = \Gamma R(x), \qquad x \in \mathbb R^n_{\ge 0},$$

where $x_i$ is the concentration of $X_i$ and the rates are only assumed to be **admissible**: each $R_j$ is $C^1$, vanishes when one of its reactants is absent, and is non-decreasing in each reactant (strictly increasing on the positive orthant), and independent of non-reactants. No functional form (mass action, Michaelis–Menten, Hill, ...) is fixed. A locally Lipschitz $V : \mathbb R^n \to \mathbb R_{\ge 0}$ is a **robust Lyapunov function (RLF)** if $V(x) = 0 \iff \Gamma R(x) = 0$, and its Dini derivative along trajectories, $\dot V(x) = \limsup_{h \to 0^+} \bigl(V(x + h\Gamma R(x)) - V(x)\bigr)/h$, is $\le 0$ for every admissible rate vector $R$.

A BIN is **linear** (monomolecular) if each reaction is $X_i \to X_j$, $\emptyset \to X_i$ (constant inflow $u_i \ge 0$) or $X_i \to \emptyset$, with arbitrary strictly increasing $C^1$ rate functions $R_{ij}, R_i$ vanishing at $0$.

In the enzymatic mechanism that replaces $X_i \to X_j$, $E_{ij}$ is a new enzyme species and $C_{ij}$ is a new intermediate complex species with concentration $c_{ij}$. In the new network, $\dot x_i$ and $\dot c_{ij}$ are the components of the right-hand side of the dynamics for $X_i$ and $C_{ij}$.

**Theorem.** Let $\mathcal N$ be a linear BIN with species set $\mathscr S$, and let $\tilde{\mathcal N}$ be obtained from it as follows. If each reaction $X_i \to X_j$ is replaced by the enzymatic mechanism $X_i + E_{ij} \rightleftharpoons C_{ij} \to X_j + E_{ij}$, then $V = \sum_{i=1}^{|\mathscr S|} |\dot x_i| + \sum_{C_{ij}} |\dot c_{ij}|$, summed over the original species and the intermediates $C_{ij}$ but not the enzymes $E_{ij}$, is an RLF for $\tilde{\mathcal N}$.

## Expansion

The enzymatic mechanism combines two steps: inserting the intermediate and then reversal, which keep the network linear, and then adding the enzyme as a catalyst. This gives graphical certificates that replace linear-programming searches for piecewise-linear RLFs.

## Sources

- M. Ali Al-Radhawi, "Graphical characterizations of robust stability in biological interaction networks", arXiv (2023). Corollary 5. <https://doi.org/10.48550/arXiv.2302.05090>. Published version: Mathematics of Control, Signals, and Systems 35(3) (2023), 585–617, <https://doi.org/10.1007/s00498-023-00350-9>; the locator refers to the arXiv version.
