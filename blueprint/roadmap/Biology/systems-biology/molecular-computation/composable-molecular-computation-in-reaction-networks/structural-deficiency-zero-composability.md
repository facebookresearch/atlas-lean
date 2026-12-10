# Structural deficiency-zero composability

This page concerns two composed molecular computers whose reduced downstream network is weakly reversible with deficiency zero. It asks which structural features of that network let the layers run in parallel and still reach the composite result.

**Setting.** A mass-action chemical reaction computer (msCRC) is a mass-action reaction network whose species are split into input species and output species. An msCRC $\mathscr{C}^1$, with input concentrations $x^1$ and output concentrations $y^1$, computes a value $\bar y^1$ as the limit of its output species $y^1$ under $\dot x^1 = f^1(x^1,y^1)$, $\dot y^1 = g^1(x^1,y^1)$. A second msCRC $\mathscr{C}^2$, with output concentrations $y^2$, reads $y^1$ as its input, $\dot y^2 = g^2(y^1, y^2)$, and computes $\bar y^2$ from the input value $\bar y^1$. Throughout, the layers are composable (the output species of $\mathscr{C}^1$ are the input species of $\mathscr{C}^2$, and no output species of $\mathscr{C}^2$ is an input species of $\mathscr{C}^1$) and satisfy two standing assumptions: (A.1) run separately, $\mathscr{C}^1$ follows $\dot x^1=f^1(x^1,y^1)$, $\dot y^1=g^1(x^1,y^1)$ from $(x^1_0,y^1_0)$, and $\mathscr{C}^2$ follows $\dot x^2=0$, $\dot y^2=g^2(x^2,y^2)$ from $x^2(0)=\bar y^1$, $y^2(0)=y^2_0$, where $x^2$ are the concentrations of its input species, so its input species act as catalysts; (A.2) along these separate runs $y^1(t)\to\bar y^1$ and $y^2(t)\to\bar y^2$. The coupled system is $\dot x^1=f^1(x^1,y^1)$, $\dot y^1=g^1(x^1,y^1)$, $\dot y^2=g^2(y^1,y^2)$ from $(x^1_0,y^1_0,y^2_0)$. The two layers are *dynamically composable* if, running all reactions in parallel as the coupled system,

$$\lim_{t\to\infty}\bigl(y^1(t), y^2(t)\bigr) = (\bar y^1, \bar y^2),$$

i.e. the downstream layer need not wait for the upstream layer to finish.

The reduced system $\tilde{\mathscr{C}}^2$ of $\mathscr{C}^2$ is obtained by removing its input species and absorbing their concentrations $y^1(t)$ into the rate constants. It is a mass-action network on the output species alone, and its dynamics are those of $y^2$. A complex is the left or right side of a reaction, and a linkage class is a connected component of the reaction graph whose nodes are the complexes and whose edges are the reactions. The network is weakly reversible if each linkage class is strongly connected. Its deficiency is $\delta=N_c-\ell-\dim\mathscr{S}$, where $N_c$ is the number of complexes, $\ell$ the number of linkage classes and $\mathscr{S}$ the stoichiometric subspace, the span of the reaction vectors $c'-c$ of its reactions $c\to c'$. The network is strongly endotactic if, for every vector $w$ not orthogonal to $\mathscr{S}$, every reaction $c\to c'$ with $w\cdot c'\neq w\cdot c$ whose source $c$ maximizes $w\cdot\tilde c$ among the sources of such reactions has $w\cdot c'<w\cdot c$, and some reaction $c\to c'$ with $w\cdot c'<w\cdot c$ has a source $c$ that maximizes $w\cdot\tilde c$ among all source complexes $\tilde c$. The trajectory $y^2(t)$ is persistent if $\liminf_{t\to\infty}y^2_i(t)>0$ for every output species $i$.

**Theorem.** Let the reduced system $\tilde{\mathscr{C}}^2$ of the downstream layer be weakly reversible with deficiency zero. Persistence, and hence dynamic composability, holds in particular if $\tilde{\mathscr{C}}^2$ has a single linkage class, has only two species, has a two-dimensional stoichiometric subspace, or is strongly endotactic.

## Depends on

- [Unique complex-balanced equilibrium of a deficiency-zero network](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-unique-equilibrium-of-deficiency.md)

## Proof depends on

- [Deficiency-zero dynamic composability theorem](deficiency-zero-dynamic-composability-theorem.md)

## Expansion

The only remaining failure mode is drift to the boundary, which persistence results (single linkage class, low dimension, strong endotacticity) exclude.

## Sources

- R. Jiang, C. Gao, D. Dochain, "Structure-conditioned input-to-state stability for layer-by-layer molecular computations in parallel chemical reaction networks", *Automatica* 193 (2026), 113224, Corollary 4.1, <https://doi.org/10.1016/j.automatica.2026.113224> (preprint arXiv:2512.07116).
