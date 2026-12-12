# SoC RLF under linearity-preserving modifications

This page is about networks built from a linear biochemical interaction network by reversing reactions, inserting intermediate complexes and regulating species. It asks which sum-of-currents (SoC) function certifies their stability for all monotone kinetics.

**Setting.** A biochemical interaction network (BIN) has species $X_1,\dots,X_n$, reactions $\mathcal R_1,\dots,\mathcal R_\nu$ and stoichiometry matrix $\Gamma \in \mathbb R^{n\times\nu}$. The entry $\Gamma_{ij}$ is the net number of molecules of $X_i$ that $\mathcal R_j$ produces. Its dynamics are

$$\dot x = \Gamma R(x), \qquad x \in \mathbb R^n_{\ge 0},$$

where $x_i$ is the concentration of $X_i$ and the rates are only assumed to be **admissible**: each $R_j$ is $C^1$, vanishes when one of its reactants is absent, and is non-decreasing in each reactant (strictly increasing on the positive orthant), and independent of non-reactants. No functional form (mass action, Michaelis–Menten, Hill, ...) is fixed. A locally Lipschitz $V : \mathbb R^n \to \mathbb R_{\ge 0}$ is a **robust Lyapunov function (RLF)** if $V(x) = 0 \iff \Gamma R(x) = 0$, and its Dini derivative along trajectories, $\dot V(x) = \limsup_{h \to 0^+} \bigl(V(x + h\Gamma R(x)) - V(x)\bigr)/h$, is $\le 0$ for every admissible rate vector $R$. For a BIN, $\dot x_i$ is the component of its vector field $\Gamma R(x)$ for the species $X_i$.

A BIN is **linear** (monomolecular) if each reaction is $X_i \to X_j$, $\emptyset \to X_i$ (constant inflow $u_i \ge 0$) or $X_i \to \emptyset$, with arbitrary strictly increasing $C^1$ rate functions $R_{ij}, R_i$ vanishing at $0$.

An **elementary modification** turns a BIN into a new BIN in one of these ways:
- **reversing a reaction**: adding the reverse $\mathcal R_{-j}$ of a reaction $\mathcal R_j$;
- **inserting an intermediate complex**: adding a species $X^*$ and replacing a reaction $\sum_i \alpha_{ij} X_i \to \sum_i \beta_{ij} X_i$ by $\sum_i \alpha_{ij} X_i \to X^*$ and $X^* \to \sum_i \beta_{ij} X_i$;
- **external regulation** of a species $X_k$: adding $X_k \rightleftharpoons \emptyset$;
- **conserved regulation** of $X_k$: adding a species $X_{n+1}$ and the reactions $X_k \rightleftharpoons X_{n+1}$.

**Theorem.** Let $\mathcal N$ be a linear BIN with species set $\mathscr S$, and let $\tilde{\mathcal N}$ be obtained from it by a finite sequence of elementary modifications. If the modifications are limited to reversing a reaction, inserting an intermediate complex, and external or conserved regulation of a species, then $\tilde{\mathcal N}$ is again linear and $V = \sum_i |\dot x_i|$, summed over **all** species of $\tilde{\mathcal N}$, is an RLF for $\tilde{\mathcal N}$.

## Expansion

These modifications keep the network linear, so the sum-of-currents RLF of linear networks applies directly. This gives graphical certificates that replace linear-programming searches for piecewise-linear RLFs.

## Sources

- M. Ali Al-Radhawi, "Graphical characterizations of robust stability in biological interaction networks", arXiv (2023). Theorem 3. <https://doi.org/10.48550/arXiv.2302.05090>. Published version: Mathematics of Control, Signals, and Systems 35(3) (2023), 585–617, <https://doi.org/10.1007/s00498-023-00350-9>; the locator refers to the arXiv version.
