# Observability of CBNs with inputs

This page explains how observability is defined for conjunctive Boolean networks that also have external inputs, and how this case is reduced to networks without inputs.

**Setting.** A *conjunctive Boolean network* (CBN) on state variables $X_1, \dots, X_n \in \{0,1\}$ updates synchronously by

$$
X_i(k+1) = \bigwedge_{j \in N_{\mathrm{in}}(X_i)} X_j(k),
$$

where $N_{\mathrm{in}}(X_i)$ is the set of state variables whose values at time $k$ are arguments of the update of $X_i$. A set of nodes is measured directly (the *directly observable* nodes, the sensors), giving outputs $y(k)$, the values of these nodes at time $k$. A *conjunctive Boolean control network* (a CBN with inputs) also has Boolean inputs $U_1(k), U_2(k), \dots$, and the update of each $X_i$ is the AND of some state variables and some inputs at time $k$. A network is *observable on $[0, N]$* if any two different initial states $X(0) = (X_1(0), \dots, X_n(0))$ give different output sequences $y(0), \dots, y(N)$. The *simplified CBN* is the CBN obtained by deleting the inputs from every update. The *minimal observability algorithm* is the polynomial-time algorithm that chooses a minimum number of additional directly observable nodes that makes a given CBN observable.

**Definition.** For conjunctive Boolean control networks (CBNs with inputs), observability on $[0, N]$ is defined by setting all inputs to $1$; since $\mathrm{AND}(1, X_1, \dots, X_k) = \mathrm{AND}(X_1, \dots, X_k)$, the analysis and the minimal observability algorithm apply to the simplified CBN.

## Related topics

- [Gene regulatory network dynamics](../../../gene-regulatory-network-dynamics/README.md)

## Sources

- Eyal Weiss and Michael Margaliot, "A Polynomial-Time Algorithm for Solving the Minimal Observability Problem in Conjunctive Boolean Networks", *IEEE Transactions on Automatic Control* 64 (2019), 2727–2736, <https://doi.org/10.1109/tac.2018.2882154>. Preprint version: arXiv:1706.04072 (2017), Definition in Section V-A (Observability of CBNs With Inputs), <https://doi.org/10.48550/arXiv.1706.04072>.
