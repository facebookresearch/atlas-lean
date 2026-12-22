# Wait-only rendez-vous protocols

A rendez-vous protocol $\mathcal P=(Q,\Sigma,q_{\mathrm{in}},q_f,T)$ is wait-only if $Q$ can be written as the disjoint union of an active set $Q_A$ and a waiting set $Q_W$, with $q_{\mathrm{in}}\in Q_A$. Every transition whose source lies in $Q_A$ is an internal action or a send, and every transition whose source lies in $Q_W$ is a reception. A state in either set may have no outgoing transitions.

## Depends on

- [Rendez-vous protocols with non-blocking semantics](rendez-vous-protocols-non-blocking.md)

## Proof depends on

None.

## Sources

- Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, "Safety Analysis of Parameterised Networks with Non-Blocking Rendez-Vous", CONCUR 2023, doi:10.4230/LIPIcs.CONCUR.2023.7; arXiv:2307.04546v1, Section 5.1.
