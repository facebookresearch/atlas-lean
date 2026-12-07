# Gain-of-function mutated steady state invariance

This page asks whether, after a rank-preserving gain-of-function mutation of a chemical reaction network, the long-term state of the mutated dynamics depends on which state of a stoichiometric compatibility class of the healthy network it starts from.

Let a chemical reaction network with $n$ species and $r$ reactions evolve by $\dot x = S v(x, k)$, $x \in \mathbb R^n_{\ge 0}$, with stoichiometric matrix $S \in \mathbb R^{n \times r}$ and $v(x,k) \in \mathbb R^r$ the vector of reaction rates, which depends on the rate constants $k$. The **stoichiometric compatibility class** of $x$ defined by a stoichiometric matrix $S$ is $SC(x) = (x + \operatorname{span} S) \cap \mathbb R^n_{\ge 0}$. A network satisfies the **global stability condition** if each compatibility class contains a unique globally asymptotically stable state, so that every trajectory starting in the class tends to it.

**Gain of function.** For a set $H \subseteq \{1, \dots, r\}$ of deactivation reactions, the gain-of-function mutation replaces $S$ by $G_H(S)$, obtained by zeroing the columns indexed by $H$ (equivalently, setting those rate constants to $0$). The healthy network evolves by $\dot x = S v(x,k)$, and the mutated network evolves by $\dot x = G_H(S) v(x,k)$; the compatibility classes of the mutated network are those defined by $G_H(S)$ in place of $S$.

**Theorem.** Assume $\operatorname{rank} G_H(S) = \operatorname{rank} S$. If both networks satisfy the global stability condition, then initial states in one class of the healthy network converge, under the mutated dynamics $\dot x = G_H(S) v(x,k)$, to one common mutated steady state.

## Depends on

- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)
- [Gain-of-function compatibility class invariance](gain-of-function-compatibility-class-invariance.md)

## Proof depends on

- [Gain-of-function compatibility class invariance](gain-of-function-compatibility-class-invariance.md)

## Expansion

By the rank condition the mutated and healthy networks have the same compatibility classes, so initial states in one class of the healthy network lie in one class of the mutated network. The global stability condition then reduces the comparison of healthy and mutated long-term behaviour to the comparison of two steady states determined by the conserved totals, which is how such networks are used to simulate the effect of oncogenic mutations (for example in G1–S cell-cycle signalling) without re-simulating from the original initial condition.

## Sources

- S. Sommariva, G. Caviglia, M. Piana, "Gain and loss of function mutations in biological chemical reaction networks: a mathematical model with application to colorectal cancer cells", Journal of Mathematical Biology 82 (2021) 55, Corollary 1, <https://doi.org/10.1007/s00285-021-01607-0>, PMCID PMC8096774.
