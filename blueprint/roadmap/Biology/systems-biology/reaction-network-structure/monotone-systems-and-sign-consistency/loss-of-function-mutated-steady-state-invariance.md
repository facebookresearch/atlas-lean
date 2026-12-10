# Loss-of-function mutated steady state invariance

This page asks how the null loss-of-function mutation of an elemental species, applied to a state of a weakly elemented chemical reaction network, acts on stoichiometric compatibility classes, and whether the mutated long-term state depends on which state of a class the mutation is applied to.

Let a chemical reaction network with $n$ species and $r$ reactions evolve by $\dot x = S v(x, k)$, $x \in \mathbb R^n_{\ge 0}$, with stoichiometric matrix $S \in \mathbb R^{n \times r}$ and $v(x,k) \in \mathbb R^r$ the vector of reaction rates, which depends on the rate constants $k$. A vector $\gamma \in \ker(S^{\top}) \cap \mathbb N^n \setminus \{0\}$ is a semi-positive conservation vector, since $\tfrac{d}{dt}\gamma^{\top}x = \gamma^{\top}Sv = 0$. Let $\gamma_1, \dots, \gamma_p$ be generators forming a basis of $\ker(S^{\top})$ ($p = n - \operatorname{rank} S$), with $\gamma_{ki}$ the $i$-th entry of $\gamma_k$, and $N$ the matrix with rows $\gamma_k^{\top}$, so $Nx(t) = Nx_0 = c$ along the trajectory from the initial state $x_0$. The **stoichiometric compatibility class** of $x$ is $SC(x) = (x + \operatorname{span} S) \cap \mathbb R^n_{\ge 0} = \{y \ge 0 : Ny = Nx\}$.

The network is assumed **weakly elemented**: after reordering, $N = [I_p, N_2]$, with $I_p$ the $p \times p$ identity matrix, so $x = (x_1, x_2)$ with elemental species $x_1 = c - N_2 x_2$ (free proteins, each in exactly one conservation law) and compounds $x_2$, whose entries $x_{2,i}$ carry the species index $i$. It satisfies the **global stability condition** if each compatibility class contains a unique globally asymptotically stable state. The healthy steady state $x_e$ is this state for the class $SC(x_0)$.

**Loss of function.** The null loss-of-function mutation of the $j$-th elemental species $A_j$ is the projection $P_{L_j}(x) = (\tilde x_1, \tilde x_2)$ with $\tilde x_{2,i} = 0$ if $\gamma_{ji} \ne 0$ and $\tilde x_{2,i} = x_{2,i}$ otherwise, and $\tilde x_1 = \tilde c - N_2\tilde x_2$, where $\tilde c$ equals $c = Nx$ with its $j$-th entry set to $0$.

**Theorem.** If $SC(x) = SC(y)$, then $N P_{L_j}(x) = N P_{L_j}(y) = \tilde c$, so $SC(P_{L_j}(x)) = SC(P_{L_j}(y))$. Under the global stability condition, trajectories from $P_{L_j}(x)$ and $P_{L_j}(y)$ converge to the same mutated steady state; in particular the mutated steady state is the same whether the mutation is applied to the initial state $x_0$ or to the healthy steady state $x_e$.

## Depends on

- [Stoichiometric subspace](../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/stoichiometric-subspace.md)

## Proof depends on

None.

## Expansion

The first claim is a direct computation: $N P_{L_j}(x) = \tilde x_1 + N_2\tilde x_2 = \tilde c$, which depends on $x$ only through $c = Nx$; removing the elemental species $A_j$ and all compounds containing it sets the total of its conservation law to zero while leaving the other totals unchanged. The global stability condition then reduces the comparison of healthy and mutated long-term behaviour to the comparison of two steady states determined by the conserved totals, which is how such networks are used to simulate the effect of oncogenic mutations (for example in G1–S cell-cycle signalling) without re-simulating from the original initial condition.

## Sources

- S. Sommariva, G. Caviglia, M. Piana, "Gain and loss of function mutations in biological chemical reaction networks: a mathematical model with application to colorectal cancer cells", Journal of Mathematical Biology 82 (2021) 55, Theorem 1, <https://doi.org/10.1007/s00285-021-01607-0>, PMCID PMC8096774.
