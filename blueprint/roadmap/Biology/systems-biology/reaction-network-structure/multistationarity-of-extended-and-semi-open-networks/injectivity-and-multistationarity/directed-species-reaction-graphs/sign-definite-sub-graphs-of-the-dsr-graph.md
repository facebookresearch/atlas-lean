# Sign-definite sub-graphs of the DSR graph

This page is about the directed species-reaction graph of a reaction system with non-autocatalytic kinetics. It asks whether the sign of the label of a sub-graph of this graph can change with the positive concentrations at which the rate derivatives are evaluated.

**Setting.** A reaction system $\dot{\vec x}=\vec N\vec v(\vec x)$ has $n$ species, $r$ reactions, stoichiometric matrix $\vec N$ and rate laws $\vec v$. Here $x_i$ is the concentration of species $S_i$, and $\vec x>0$ means that all concentrations are positive. Throughout, all reactions are irreversible and each species occurs on at most one side of each reaction (reactions such as $A+B\to2A$ are excluded). Kinetics is *non-autocatalytic* (NAC) if $\partial v_j/\partial x_i>0$ when species $S_i$ is a substrate of reaction $R_j$ and all concentrations are positive, and $\partial v_j/\partial x_i\equiv0$ otherwise (mass action and Michaelis-Menten are NAC).

**DSR graph.** The *directed species-reaction graph* $G$ is bipartite on species vertices $V_S$ and reaction vertices $V_R$ with *rate edges* $S_i\to R_j$ labelled $\partial v_j/\partial x_i$ (when not identically zero) and *stoichiometric edges* $R_j\to S_i$ labelled $N_{ij}$ (when nonzero). For a sub-graph $H$ of $G$, $\lambda(H)$ is the product of the labels of all its edges, and $\lambda_{RS}(H)$ is the product of the labels of its stoichiometric edges. A sub-graph $H$ is *sign-definite* if the sign of $\lambda(H)$, evaluated at $\vec x$, does not depend on $\vec x$.

**Proposition.** For NAC kinetics every sub-graph $H$ of $G$ with at least one stoichiometric edge is sign-definite: $\mathrm{sign}\,\lambda(H)=\mathrm{sign}\,\lambda_{RS}(H)$, independently of $\vec x>0$.

## Sources

- Hans-Michael Kaltenbach, "A Unified View on Bipartite Species-reaction Graphs and Their Relation to Interaction Graphs and Qualitative Dynamics of Chemical Reaction Networks", Electronic Notes in Theoretical Computer Science 350 (2020), 73–90, <https://doi.org/10.1016/j.entcs.2020.06.005>; numbering as in arXiv:1210.0320: Proposition 5.2.
