# Birth-death transience without coagulation

This page studies a compartment model whose internal chemistry is the birth-death process of one species $S$. The count of $S$ also sets the fragmentation rate of each compartment, and compartments never coagulate. The page asks for conditions on the rate constants under which every state of this model is transient.

**Setting.** A population of compartments (cells, vesicles) is modelled as a continuous-time Markov chain. Each compartment holds $x\in\mathbb Z_{\ge0}$ copies of one species $S$. These copies evolve independently in each compartment by the birth-death chemistry $0\rightleftarrows S$. A copy is produced at rate $\kappa_b$, and when there are $x$ copies, one is degraded at rate $\kappa_d x$.

Compartments also undergo the following reactions:

- *inflow* $0\to C$ at rate $\kappa_I$, the new compartment's contents drawn from a distribution $\mu$ on $\mathbb Z_{\ge0}$;
- *exit* $C\to0$ at rate $\kappa_E$ per compartment, deleting its contents;
- *coagulation* $2C\to C$ at rate $\kappa_C$ per pair, contents added;
- **content-dependent fragmentation** $C\to2C$ at rate $\kappa_F S_C$, where $S_C=x$ is the copy number of $S$ in the compartment.

In fragmentation, the contents are split between two daughters by a distribution $\psi$. A parent with $x$ copies gives daughters with $y$ and $x-y$ copies with probability $\psi(x,y)$, and $\psi(x,y)$ is zero when $y>x$. All rate constants are non-negative.

The coarse-grained state records how many compartments have each content $x$. The Markov chain of this state is the compartment model. Let $\lambda=\sum_x\mu(x)\,x$ be the mean content of an inflowing compartment. A state is *transient* if the chain started there returns to it with probability less than one.

**Theorem.** Let the internal chemistry be $0\rightleftarrows S$ with production rate $\kappa_b$ and degradation rate $\kappa_d$, and $\lambda<\infty$. Then, if $(\kappa_F-\kappa_E)\kappa_b>(\kappa_E+\kappa_d)\kappa_E$, $\kappa_I>0$ and $\kappa_C=0$, all states are transient.

## Expansion

In this birth-death model, a tagged lineage's expected $S$-mass grows at rate $\kappa_b$ and fragments at rate proportional to $S$. This gives the explicit inequalities that separate recurrence from transience.

## Sources

- D. F. Anderson, A. S. Howells, D. Rojas La Luz, "Stochastic reaction networks within interacting compartments with content-dependent fragmentation", *Bulletin of Mathematical Biology* 88(7) (2026), 106, Proposition 4.4, <https://doi.org/10.1007/s11538-026-01659-7> (preprint arXiv:2511.10223).
