# Extension models preserve conservation laws

This page compares the conservation laws of a mass-action reaction network (the core model) with those of a network obtained from it by inserting intermediate species (an extension model).

**Setting.** A *reaction network* has species, complexes (non-negative integer combinations of species) and reactions $y \to y'$ between complexes. Each reaction has mass-action rate $\kappa_{y\to y'} c^{y}$, where $\kappa_{y\to y'} > 0$ is its rate constant, $c_i$ is the concentration of species $i$, $y_i$ is its coefficient in $y$, and $c^{y} = \prod_i c_i^{y_i}$. The concentrations $x$ of all species evolve by $\dot x = \sum_{y \to y'} \kappa_{y\to y'} x^{y} (y' - y)$. An *intermediate* is a species $Y$ that is produced in at least one reaction, consumed in at least one reaction, and appears only in the complex consisting of $Y$ alone. A *core model* is a network on core complexes $y$ with core species concentrations $c$. An *extension model* of it has complexes that are core complexes or intermediates $Y_1, \dots, Y_p$ (concentrations $u_1, \dots, u_p$), has reactions only between these, and returns the core model when every path $y \to Y_{i_1} \to \dots \to Y_{i_k} \to y'$ through intermediates is collapsed into one reaction $y \to y'$ (directions preserved). Every intermediate is assumed to lie on such a path, that is, to be reachable from some core complex and to reach some core complex through reactions via intermediates only. The source's proofs use this, stating that it follows from the definition of intermediates. It does not, and without it the theorem below fails: adding a separate component $Y_1 \rightleftharpoons Y_2$ creates the conservation law $u_1 + u_2$ with no core counterpart.

The *stoichiometric space* of a network is the span of the vectors $y' - y$ over its reactions. A *conservation law* is a vector $\omega = (\lambda_1, \lambda_2, \dots)$ orthogonal to the stoichiometric space, so that $\sum_i \lambda_i x_i$ is constant in time. A *core law* is a conservation law of the core model, a linear combination of the core concentrations $c$. An *extension law* is a conservation law of the extension model, a linear combination of the concentrations $c$ and $u_1, \dots, u_p$.

**Theorem.** The conservation laws of the core model are in one-to-one correspondence with those of any extension model: each extension law is a core law plus a linear combination of the $u_i$.

## Proof sketch

Conservation laws correspond because every intermediate lies in exactly one connected component, so each core law extends by assigning to $Y_i$ the value the law takes on the complexes of its component.

## Sources

- Elisenda Feliu and Carsten Wiuf, "Simplifying biochemical models with intermediate species", *Journal of The Royal Society Interface* 10 (2013), 20130484, <https://doi.org/10.1098/rsif.2013.0484>. Preprint version: arXiv:1303.6737 (2013), Theorem 1, <https://doi.org/10.48550/arXiv.1303.6737>.
