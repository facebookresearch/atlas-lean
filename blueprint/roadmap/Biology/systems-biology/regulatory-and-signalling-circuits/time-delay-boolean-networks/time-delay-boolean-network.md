# Time-delay Boolean network

This page defines the time-delay Boolean network. It is a gene-network model in which a regulated gene does not have to respond at the next time step. The page answers which relations can link a Boolean function of input genes to a target gene.

**Classical Boolean network.** Genes $v_1,\dots,v_n$ take states in $\{0,1\}$ (off/on). In a Boolean network each $v_i$ has input genes $v_{i_1},\dots,v_{i_k}$ and a Boolean function $f_i$ with $v_i(t+1) = f_i\big(v_{i_1}(t),\dots,v_{i_k}(t)\big)$, where $t$ is a discrete time step. Writing $v_i'$ for the state at $t+1$, each sample is an input/output pair (expression profile at $t$, profile at $t+1$).

**Definition.** Let $g = g(x_{i_1},\dots,x_{i_k})$ be a Boolean function of the states $x_{i_1},\dots,x_{i_k}$ of input genes, and let $z$ be a target gene, with $\bar z$ its dual ($1-z$). The function $g$ is a *prerequisite* for $z$, written $g \prec z$, when the on-status of $g$ at time $t$ is necessary for the on-status of $z$ at time $t+1$. If $g(t) = 0$ then $z(t+1) = 0$, while $g(t) = 1$ allows either output, which models a delayed effect. The function $g$ is *similar* to $z$, written $g \sim z$, when $z(t+1) = g(t)$, the classical deterministic rule. In a time-delay Boolean network, the admissible relations for each target are $g\prec z$, $g\prec\bar z$ and $g\sim z$. A prerequisite or similarity involving $\bar g$ can be rewritten with another Boolean function in place of $g$. If both $g_1 \prec z$ and $g_2 \prec \bar z$ hold and $g_2 = \bar g_1$, the two combine to $g_1 \sim z$. A time-delay Boolean network is therefore non-deterministic: an input state may have several possible outputs.

## Expansion

Requiring every regulated gene to respond at the next time step is the main criticism of deterministic Boolean networks. A prerequisite relation keeps the logical structure of a Boolean rule but makes only the "off" implication certain. So it covers delayed and context-dependent activation as well as the classical rule (two opposite prerequisites with dual functions give a similarity).

## Sources

- T.-H. Chueh, H. H.-S. Lu, "Inference of biological pathway from gene expression profiles by time delay boolean networks", PLoS ONE 7(8) (2012) e42095, section The Structure of Time Delay Boolean Network, <https://doi.org/10.1371/journal.pone.0042095>, PMCID PMC3432056.
