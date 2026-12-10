# Elimination of intermediates at steady state

This page concerns the steady-state equations of the intermediate species in an extension model of a mass-action core network. It asks whether these equations express the intermediate concentrations in terms of the core species concentrations, and in what form.

**Setting.** A *reaction network* has species, complexes (non-negative integer combinations of species) and reactions $y \to y'$ between complexes. Each reaction has mass-action rate $\kappa_{y\to y'} c^{y}$, where $\kappa_{y\to y'} > 0$ is its rate constant, $c_i$ is the concentration of species $i$, $y_i$ is its coefficient in $y$, and $c^{y} = \prod_i c_i^{y_i}$. The concentrations $x$ of all species evolve by $\dot x = \sum_{y \to y'} \kappa_{y\to y'} x^{y} (y' - y)$. An *intermediate* is a species $Y$ that is produced in at least one reaction, consumed in at least one reaction, and appears only in the complex consisting of $Y$ alone. A *core model* is a network on core complexes $y$ with core species concentrations $c$. An *extension model* of it has complexes that are core complexes or intermediates $Y_1, \dots, Y_p$ (concentrations $u_1, \dots, u_p$), has reactions only between these, and returns the core model when every path $y \to Y_{i_1} \to \dots \to Y_{i_k} \to y'$ through intermediates is collapsed into one reaction $y \to y'$ (directions preserved). The *extension rate constants* are the rate constants $\kappa$ of the extension model's reactions. Sums over $y$ run over the core complexes. Every intermediate is assumed to lie on such a path, that is, to be reachable from some core complex and to reach some core complex through reactions via intermediates only. The source's proofs use this, stating that it follows from the definition of intermediates. It does not, and without it the theorem below fails: for the core $A \to B$, adding $A \to Y_1$ and $Y_1 \rightleftharpoons Y_2$ gives $\dot u_1 + \dot u_2 = \kappa_{A \to Y_1}c_A > 0$, so $\dot u = 0$ has no solution with $c_A > 0$.

**Theorem.** The equations $\dot u_i = 0$ for all intermediates can always be solved, and at steady state

$$u_i = \sum_{y} \mu_{i,y}\, c^{y},$$

where each $\mu_{i,y} \ge 0$ is a rational function of the extension rate constants only, and $\mu_{i,y} > 0$ if and only if there is a reaction path $y \to \dots \to Y_i$ passing only through intermediates.

## Proof sketch

The intermediate equations are linear in $u$: $\dot u = A u + z(c)$. Here $z_i = \sum_{y} \kappa_{y \to Y_i} c^{y}$ is a sum of core monomials. $A$ is a compartmental matrix with off-diagonal entries $a_{i,j} = \kappa_{Y_j \to Y_i}$ and diagonal entries $a_{i,i}$ equal to minus the total rate constant of the reactions out of $Y_i$. All eigenvalues of $A$ have negative real part, so $u = -A^{-1} z(c)$. The matrix-tree theorem gives the positivity pattern of $-A^{-1}$ in terms of directed paths among intermediates.

## Sources

- Elisenda Feliu and Carsten Wiuf, "Simplifying biochemical models with intermediate species", *Journal of The Royal Society Interface* 10 (2013), 20130484, <https://doi.org/10.1098/rsif.2013.0484>. Preprint version: arXiv:1303.6737 (2013), Theorem 2, <https://doi.org/10.48550/arXiv.1303.6737>.
