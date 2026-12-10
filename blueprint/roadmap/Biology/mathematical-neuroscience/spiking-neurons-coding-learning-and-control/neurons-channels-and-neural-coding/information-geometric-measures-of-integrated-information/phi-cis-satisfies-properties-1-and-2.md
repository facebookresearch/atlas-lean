# Phi_CIS satisfies Properties 1 and 2

This page concerns the integrated-information measure built on the causally split model, which is defined by conditional independence statements, and asks whether it meets the two desiderata postulated for such measures.

**Setting.** A system of $n$ units (for example neurons), indexed by $I = \{1, \dots, n\}$, has states $X = (X_1, \dots, X_n)$ at time $t$ and $Y = (Y_1, \dots, Y_n)$ at time $t+1$, with finite state spaces and a strictly positive joint law $\tilde P$ on $Z = (X, Y)$ (the source restricts attention to strictly positive distributions throughout). For $i \in I$, $X_{I \setminus \{i\}} = (X_j)_{j \ne i}$. An integrated-information measure is the Kullback-Leibler distance from $\tilde P$ to a **split model** $\mathcal M$ in which causal cross-connections $X_j \to Y_i$ ($j \ne i$) are removed,
$$
\Phi_{\mathcal M}(\tilde P) = \inf_{Q \in \mathcal M} D_Z(\tilde P \,\|\, Q),
$$
where $D_Z(P \,\|\, Q) = \sum_z P(z) \log \frac{P(z)}{Q(z)}$ is the Kullback-Leibler divergence of laws on $Z$.

**Desiderata.** (Property 1) the split model has no causal cross-influences, $Q(Y_j \mid X) = Q(Y_j \mid X_{I \setminus \{i\}})$ for $i \ne j$; (Property 2) the measure is bounded by the mutual information, $\Phi_{\mathcal M}(\tilde P) \le I(X;Y)$, where $I(X;Y) = \sum_{x, y} \tilde P(x, y) \log \frac{\tilde P(x, y)}{\tilde P(x)\tilde P(y)}$; this holds when $\mathcal M$ contains $\mathcal M_I = \{Q : Q(x, y) = Q(x)Q(y)\}$, which is the source's stronger Property 3.

**Integrated information.** The causally split model is $\mathcal M_{CIS} = \{Q : Q(Y_i \mid X) = Q(Y_i \mid X_i) \text{ for all } i\}$, i.e. $Y_i \perp X_{I\setminus\{i\}} \mid X_i$, and $\Phi_{CIS} = \Phi_{\mathcal M_{CIS}}(\tilde P)$.

**Proposition.** $\Phi_{CIS}$ satisfies both properties: its split model $\mathcal M_{CIS}$ satisfies Property 1, and $\Phi_{CIS}(\tilde P) \le I(X;Y)$ for every strictly positive $\tilde P$ on $Z$.

## Expansion

The measure $\Phi_{CIS}$ is defined only by conditional independences, without a graphical model.

## Sources

- C. Langer, N. Ay, "Complexity as Causal Information Integration", Entropy 22(10) (2020) 1107, Section 1.1, subsection on Integrated Information (the causally split model), <https://doi.org/10.3390/e22101107>, PMCID PMC7597220.
