# No hidden structure enlarges the CII split model

This page asks whether the split model of causal information integration can be enlarged, while still removing all causal cross-influences, by adding more complicated hidden structure to the graph of the stochastic interaction.

**Setting.** A system of $n$ units (for example neurons), indexed by $I = \{1, \dots, n\}$, has states $X = (X_1, \dots, X_n)$ at time $t$ and $Y = (Y_1, \dots, Y_n)$ at time $t+1$, with finite state spaces; models are sets of strictly positive laws $Q$ on $Z = (X, Y)$ (the source restricts attention to strictly positive distributions throughout). For $i \in I$, $X_{I \setminus \{i\}} = (X_j)_{j \ne i}$.

**Property 1.** A model has no causal cross-influences when every $Q$ in it satisfies $Q(Y_j \mid X) = Q(Y_j \mid X_{I \setminus \{i\}})$ for $i \ne j$.

**Causal information integration.** With a hidden common exterior influence $W$ with $m$ states $w_1, \dots, w_m$, independent of $X$, let
$$
\mathcal M_{CII}^m = \Big\{ P : P(z) = \sum_{j=1}^m Q(x)\, Q(w_j) \prod_{i=1}^n Q(y_i \mid x_i, w_j) \Big\}, \qquad \mathcal M_{CII} = \overline{\textstyle\bigcup_m \mathcal M_{CII}^m},
$$
where $Q$ ranges over laws of $(X, W, Y)$ and the bar denotes closure in the set of laws on $Z$.

**Graphs.** A chain graph has directed and undirected edges, and its vertices split into chain components such that edges inside a component are undirected, edges between components are directed, and there are no directed cycles between components. A chain mixed graph also has arcs $\leftrightarrow$, which appear when one marginalizes over a common hidden influence, and has no semi-directed cycles. The source obtains it from a chain graph with hidden vertices by marginalizing over these vertices, and its model is the set of laws on $Z$ that satisfy the conditional independence statements the graph encodes. The stochastic-interaction graph is the graph of $\mathcal M_{SI} = \{Q : Q(Y \mid X) = \bigotimes_i Q(Y_i \mid X_i)\}$, with undirected edges among the $X_i$ and the directed edges $X_i \to Y_i$. Adding hidden structure means adding hidden vertices and edges so that the whole graph is still a chain graph.

**Theorem.** In the setting above, no chain mixed graph obtained by adding more complicated hidden structure to the stochastic-interaction graph yields a model satisfying Property 1 that strictly contains $\mathcal M_{CII}$.

## Sources

- C. Langer, N. Ay, "Complexity as Causal Information Integration", Entropy 22(10) (2020) 1107, Section 2.1.2, Theorem 2, <https://doi.org/10.3390/e22101107>, PMCID PMC7597220.
