# Maximality of the causally split model

This page concerns the causally split model of integrated information and asks how it relates to the other split models that remove all causal cross-influences, that is, to every model obeying the Markov condition called Property 1.

**Setting.** A system of $n$ units (for example neurons), indexed by $I = \{1, \dots, n\}$, has states $X = (X_1, \dots, X_n)$ at time $t$ and $Y = (Y_1, \dots, Y_n)$ at time $t+1$, with finite state spaces; split models $\mathcal M$ are sets of strictly positive laws $Q$ on $Z = (X, Y)$ (the source restricts attention to strictly positive distributions throughout). For $i \in I$, $X_{I \setminus \{i\}} = (X_j)_{j \ne i}$.

**Property 1.** A split model has no causal cross-influences when every $Q$ in it satisfies $Q(Y_j \mid X) = Q(Y_j \mid X_{I \setminus \{i\}})$ for $i \ne j$.

**Integrated information.** The causally split model is $\mathcal M_{CIS} = \{Q : Q(Y_i \mid X) = Q(Y_i \mid X_i) \text{ for all } i\}$, i.e. $Y_i \perp X_{I\setminus\{i\}} \mid X_i$.

**Proposition.** Among split models of strictly positive laws on $Z$, every model satisfying Property 1 is contained in $\mathcal M_{CIS}$.

## Sources

- C. Langer, N. Ay, "Complexity as Causal Information Integration", Entropy 22(10) (2020) 1107, Section 1.1, subsection on Integrated Information, and Appendix B, <https://doi.org/10.3390/e22101107>, PMCID PMC7597220.
