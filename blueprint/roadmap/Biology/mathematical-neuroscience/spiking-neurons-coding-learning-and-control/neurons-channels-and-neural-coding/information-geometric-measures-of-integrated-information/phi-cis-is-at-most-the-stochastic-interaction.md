# Phi_CIS is at most the stochastic interaction

This page compares two split models of integrated information, the fully split model of the stochastic interaction and the causally split model defined by conditional independences, and the measures they induce.

**Setting.** A system of $n$ units (for example neurons), indexed by $I = \{1, \dots, n\}$, has states $X = (X_1, \dots, X_n)$ at time $t$ and $Y = (Y_1, \dots, Y_n)$ at time $t+1$, with finite state spaces and a strictly positive joint law $\tilde P$ on $Z = (X, Y)$ (the source restricts attention to strictly positive distributions throughout). For $i \in I$, $X_{I \setminus \{i\}} = (X_j)_{j \ne i}$. An integrated-information measure is the Kullback-Leibler distance from $\tilde P$ to a **split model** $\mathcal M$ in which causal cross-connections $X_j \to Y_i$ ($j \ne i$) are removed,
$$
\Phi_{\mathcal M}(\tilde P) = \inf_{Q \in \mathcal M} D_Z(\tilde P \,\|\, Q),
$$
where $D_Z(P \,\|\, Q) = \sum_z P(z) \log \frac{P(z)}{Q(z)}$ is the Kullback-Leibler divergence of laws on $Z$.

**Stochastic interaction.** The split model is $\mathcal M_{SI} = \{Q : Q(Y \mid X) = \bigotimes_i Q(Y_i \mid X_i)\}$, the laws whose conditional law of $Y$ given $X$ is the product over units of the single-unit conditionals $Q(Y_i \mid X_i)$, and $\Phi_{SI} = \Phi_{\mathcal M_{SI}}(\tilde P)$.

**Integrated information.** The causally split model is $\mathcal M_{CIS} = \{Q : Q(Y_i \mid X) = Q(Y_i \mid X_i) \text{ for all } i\}$, i.e. $Y_i \perp X_{I\setminus\{i\}} \mid X_i$, and $\Phi_{CIS} = \Phi_{\mathcal M_{CIS}}(\tilde P)$.

**Proposition.** One has $\mathcal M_{SI} \subseteq \mathcal M_{CIS}$, so $\Phi_{CIS} \le \Phi_{SI}$ for every strictly positive $\tilde P$ on $Z$.

## Sources

- C. Langer, N. Ay, "Complexity as Causal Information Integration", Entropy 22(10) (2020) 1107, Section 2.1.2, relations among the models, <https://doi.org/10.3390/e22101107>, PMCID PMC7597220.
