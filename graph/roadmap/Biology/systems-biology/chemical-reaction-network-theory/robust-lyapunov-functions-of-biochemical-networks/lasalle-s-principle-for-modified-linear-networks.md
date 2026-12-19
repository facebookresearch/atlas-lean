# LaSalle's principle for modified linear networks

The robust Lyapunov functions of biochemical networks are non-strict, so proving convergence needs a LaSalle-type argument. This page asks for which networks built from linear networks that argument goes through with their sum-of-currents functions.

**Setting.** A biochemical interaction network (BIN) has species $X_1,\dots,X_n$, reactions $\mathcal R_1,\dots,\mathcal R_\nu$ and stoichiometry matrix $\Gamma \in \mathbb R^{n\times\nu}$. The entry $\Gamma_{ij}$ is the net number of molecules of $X_i$ that $\mathcal R_j$ produces. Its dynamics are

$$\dot x = \Gamma R(x), \qquad x \in \mathbb R^n_{\ge 0},$$

where $x_i$ is the concentration of $X_i$ and the rates are only assumed to be **admissible**: each $R_j$ is $C^1$, vanishes when one of its reactants is absent, and is non-decreasing in each reactant (strictly increasing on the positive orthant), and independent of non-reactants. No functional form (mass action, Michaelis–Menten, Hill, ...) is fixed. A locally Lipschitz $V : \mathbb R^n \to \mathbb R_{\ge 0}$ is a **robust Lyapunov function (RLF)** if $V(x) = 0 \iff \Gamma R(x) = 0$, and its Dini derivative along trajectories, $\dot V(x) = \limsup_{h \to 0^+} \bigl(V(x + h\Gamma R(x)) - V(x)\bigr)/h$, is $\le 0$ for every admissible rate vector $R$. For a BIN, $\dot x_i$ is the component of its vector field $\Gamma R(x)$ for the species $X_i$.

A network with RLF $V$ **satisfies LaSalle's invariance principle** if this holds: every bounded solution $\tilde x(t)$ with $\dot V(\tilde x(t)) = 0$ for all $t \ge 0$ has $V(\tilde x(t)) = 0$ for all $t \ge 0$.

A BIN is **linear** (monomolecular) if each reaction is $X_i \to X_j$, $\emptyset \to X_i$ (constant inflow $u_i \ge 0$) or $X_i \to \emptyset$, with arbitrary strictly increasing $C^1$ rate functions $R_{ij}, R_i$ vanishing at $0$.

An **elementary modification** turns a BIN into a new BIN in one of these ways:
- **reversing a reaction**: adding the reverse $\mathcal R_{-j}$ of a reaction $\mathcal R_j$;
- **inserting an intermediate complex**: adding a species $X^*$ and replacing a reaction $\sum_i \alpha_{ij} X_i \to \sum_i \beta_{ij} X_i$ by $\sum_i \alpha_{ij} X_i \to X^*$ and $X^* \to \sum_i \beta_{ij} X_i$;
- **external regulation** of a species $X_k$: adding $X_k \rightleftharpoons \emptyset$;
- **conserved regulation** of $X_k$: adding a species $X_{n+1}$ and the reactions $X_k \rightleftharpoons X_{n+1}$;
- **adding a catalyst** for $X_i$: adding a species $X_i^-$, with no new reactions, that becomes a product of every reaction that has $X_i$ as a reactant and a reactant of every reaction that has $X_i$ as a product, with the same coefficients;
- **adding a dimer** for $X_i$: adding a species $X_i^+$, with no new reactions, that becomes a reactant of every reaction that has $X_i$ as a reactant and a product of every reaction that has $X_i$ as a product, with the same coefficients.

When $\tilde{\mathcal N}$ is obtained from $\mathcal N$, the original species are listed first.

**Theorem.** Let a network and a function $V$ be one of the following:

1. a linear BIN, with $V = \sum_i |\dot x_i|$ summed over all its species;
2. a network $\tilde{\mathcal N}$ obtained from a linear BIN $\mathcal N$ with species set $\mathscr S$ by a finite sequence of elementary modifications, where either (a) the modifications are limited to reversing a reaction, inserting an intermediate complex, and external or conserved regulation of a species, and $V = \sum_i |\dot x_i|$ is summed over all species of $\tilde{\mathcal N}$; or (b) the modifications are limited to adding a catalyst and adding a dimer, and $V = \sum_{i=1}^{|\mathscr S|} |\dot x_i|$ is summed over the original species of $\mathcal N$ only.

Then the network satisfies LaSalle's invariance principle with respect to $V$ (which holds for the networks in item 2 as well as for those in item 1).

## Sources

- M. Ali Al-Radhawi, "Graphical characterizations of robust stability in biological interaction networks", arXiv (2023). Theorem 10. <https://doi.org/10.48550/arXiv.2302.05090>. Published version: Mathematics of Control, Signals, and Systems 35(3) (2023), 585–617, <https://doi.org/10.1007/s00498-023-00350-9>; the locator refers to the arXiv version.
