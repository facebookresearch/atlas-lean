# Reduced mass-action kinetics of the core model

This page concerns what remains of the dynamics of an extension model once the intermediate concentrations are replaced by their steady-state expressions in the core species. It also asks how the steady states of the extension model relate to those of the core model.

**Setting.** A *reaction network* has species, complexes (non-negative integer combinations of species) and reactions $y \to y'$ between complexes. Each reaction has mass-action rate $\kappa_{y\to y'} c^{y}$, where $\kappa_{y\to y'} > 0$ is its rate constant, $c_i$ is the concentration of species $i$, $y_i$ is its coefficient in $y$, and $c^{y} = \prod_i c_i^{y_i}$. The concentrations $x$ of all species evolve by $\dot x = \sum_{y \to y'} \kappa_{y\to y'} x^{y} (y' - y)$. An *intermediate* is a species $Y$ that is produced in at least one reaction, consumed in at least one reaction, and appears only in the complex consisting of $Y$ alone. A *core model* is a network on core complexes $y$ with core species concentrations $c$. An *extension model* of it has complexes that are core complexes or intermediates $Y_1, \dots, Y_p$ (concentrations $u_1, \dots, u_p$), has reactions only between these, and returns the core model when every path $y \to Y_{i_1} \to \dots \to Y_{i_k} \to y'$ through intermediates is collapsed into one reaction $y \to y'$ (directions preserved). Every intermediate is assumed to lie on such a path, that is, to be reachable from some core complex and to reach some core complex through reactions via intermediates only. The source's proofs use this, stating that it follows from the definition of intermediates. It does not, and without it the theorem below fails: for the core $A \to B$, adding $A \to Y_1$ and $Y_1 \rightleftharpoons Y_2$ gives $\dot u_1 + \dot u_2 = \kappa_{A \to Y_1}c_A > 0$, so $\dot u = 0$ has no solution with $c_A > 0$.

By [Elimination of intermediates at steady state](elimination-of-intermediates-at-steady-state.md), the equations $\dot u_i = 0$ give at steady state the expressions $u_i = \sum_y \mu_{i,y} c^{y}$, summed over core complexes $y$, where each $\mu_{i,y} \ge 0$ depends only on the rate constants of the extension model. Below, $\kappa_{y \to y'}$ is the rate constant of a reaction $y \to y'$ between core complexes in the extension model, and $\kappa_{Y_j \to y'}$ is that of a reaction $Y_j \to y'$. Each is taken as $0$ when the reaction is absent.

**Theorem.** Substituting these expressions into the equations for $\dot c$ gives a mass-action system for the core model with rate constants

$$\tau_{y\to y'} = \kappa_{y\to y'} + \sum_{j=1}^p \kappa_{Y_j \to y'}\, \mu_{j,y},$$

so steady states of the extension model are in bijection with pairs (steady state $c$ of the core model with constants $\tau$, the induced $u$).

## Proof sketch

Substituting into the core equations collapses each path to an effective reaction. This is the familiar quasi-steady-state reduction, here exact at steady state and requiring no time-scale separation.

## Sources

- Elisenda Feliu and Carsten Wiuf, "Simplifying biochemical models with intermediate species", *Journal of The Royal Society Interface* 10 (2013), 20130484, <https://doi.org/10.1098/rsif.2013.0484>. Preprint version: arXiv:1303.6737 (2013), Theorem 3, <https://doi.org/10.48550/arXiv.1303.6737>.
