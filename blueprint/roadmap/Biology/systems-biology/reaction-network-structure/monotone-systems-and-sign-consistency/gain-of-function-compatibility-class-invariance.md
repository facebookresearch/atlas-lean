# Gain-of-function compatibility class invariance

This page asks when a gain-of-function mutation, which removes a set of deactivation reactions from a chemical reaction network by zeroing columns of its stoichiometric matrix, leaves the conservation laws and the stoichiometric compatibility classes of the network unchanged.

Let a chemical reaction network with $n$ species and $r$ reactions evolve by $\dot x = S v(x, k)$, $x \in \mathbb R^n_{\ge 0}$, with stoichiometric matrix $S \in \mathbb R^{n \times r}$ and $v(x,k) \in \mathbb R^r$ the vector of reaction rates, which depends on the rate constants $k$. A vector $\gamma \in \ker(S^{\top}) \cap \mathbb N^n \setminus \{0\}$ is a semi-positive conservation vector, since $\tfrac{d}{dt}\gamma^{\top}x = \gamma^{\top}Sv = 0$. The **stoichiometric compatibility class** of $x$ defined by a stoichiometric matrix $S$ is $SC(x) = (x + \operatorname{span} S) \cap \mathbb R^n_{\ge 0}$. Because $\operatorname{span} S = (\ker S^{\top})^{\perp}$, it equals $(x + (\ker S^{\top})^{\perp}) \cap \mathbb R^n_{\ge 0}$, so the classes are fixed by $\ker S^{\top}$.

**Gain of function.** For a set $H \subseteq \{1, \dots, r\}$ of deactivation reactions, the gain-of-function mutation replaces $S$ by $G_H(S)$, obtained by zeroing the columns indexed by $H$ (equivalently, setting those rate constants to $0$). The healthy network has stoichiometric matrix $S$, and the mutated network has stoichiometric matrix $G_H(S)$; the compatibility classes of the mutated network are those defined by $G_H(S)$ in place of $S$.

**Theorem.** If $\operatorname{rank} G_H(S) = \operatorname{rank} S$, then $\ker G_H(S)^{\top} = \ker S^{\top}$, so the mutated and healthy networks have the same compatibility classes.

## Depends on

- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)

## Proof depends on

None.

## Expansion

The proof uses $\ker S^{\top} \subseteq \ker G_H(S)^{\top}$ (a vector orthogonal to all columns is orthogonal to the remaining ones), and equal rank gives equal dimension, hence equality. When removing reactions drops the rank, new conservation laws appear and the mutated network has finer compatibility classes, so the long-term state can depend on more of the initial condition.

## Sources

- S. Sommariva, G. Caviglia, M. Piana, "Gain and loss of function mutations in biological chemical reaction networks: a mathematical model with application to colorectal cancer cells", Journal of Mathematical Biology 82 (2021) 55, Theorem 2, <https://doi.org/10.1007/s00285-021-01607-0>, PMCID PMC8096774.
