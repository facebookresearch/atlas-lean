# Bayes correlated equilibria are the Bayes Nash behavior of expanded information structures

Let $G$ be a basic game and $S = (T, \pi)$ an information structure, as in [Bayes correlated equilibrium](bayes-correlated-equilibrium.md).

An information structure $S^* = (T^*, \pi^*)$ is a *combination* of $S^1 = (T^1, \pi^1)$ and $S^2 = (T^2, \pi^2)$ if $T_i^* = T_i^1 \times T_i^2$ for every player $i$ and $\pi^*$ has marginals $\pi^1$ and $\pi^2$: $\sum_{t^2} \pi^*(t^1, t^2 \mid \theta) = \pi^1(t^1 \mid \theta)$ and $\sum_{t^1} \pi^*(t^1, t^2 \mid \theta) = \pi^2(t^2 \mid \theta)$ for all $t^1$, $t^2$ and $\theta$ (signals of the two structures may be correlated in any way given $\theta$). $S^*$ is an *expansion* of $S^1$ if it is a combination of $S^1$ and some information structure $S^2$.

A (behavioral) strategy profile of $(G, S^*)$ is $\beta = (\beta_i)_i$ with $\beta_i : T_i^* \to \Delta(A_i)$. It is a *Bayes Nash equilibrium* if, for every $i$, every $t_i \in T_i^*$ and every $a_i$ with $\beta_i(a_i \mid t_i) > 0$, the action $a_i$ maximizes

$$
\sum_{a_{-i}, t_{-i}, \theta} \psi(\theta)\, \pi^*((t_i, t_{-i}) \mid \theta) \prod_{j \ne i} \beta_j(a_j \mid t_j)\, u_i((a_i', a_{-i}), \theta)
$$

over $a_i' \in A_i$. When $S^*$ is a combination of $S^1$ and $S^2$, the profile $\beta$ *induces* the decision rule $\sigma$ of $(G, S^1)$ given by

$$
\sigma(a \mid t^1, \theta) = \frac{\sum_{t^2 \in T^2} \pi^*(t^1, t^2 \mid \theta) \prod_{j=1}^I \beta_j(a_j \mid t_j^1, t_j^2)}{\pi^1(t^1 \mid \theta)} \quad \text{whenever } \pi^1(t^1 \mid \theta) > 0 .
$$

**Theorem.** A decision rule $\sigma$ of $(G, S)$ is a Bayes correlated equilibrium of $(G, S)$ if and only if there are an expansion $S^*$ of $S$ and a Bayes Nash equilibrium of $(G, S^*)$ that induces $\sigma$.

This is the incomplete-information analogue of Aumann's characterization of correlated equilibrium: the extra signals of the expansion can always be taken to be the recommended actions themselves.

## Depends on

- [Bayes correlated equilibrium](bayes-correlated-equilibrium.md)

## Proof depends on

No page beyond the definition linked under Depends on: both directions are computations from the definitions. The source makes the recommended actions extra signals of a combined information structure, under which truthful play is a Bayes Nash equilibrium, and conversely sums the Bayes Nash conditions over the added signals to obtain obedience.

## Sources

- D. Bergemann and S. Morris, "Bayes correlated equilibrium and the comparison of information structures in games", *Theoretical Economics* 11(2) (2016), 487–522, <https://doi.org/10.3982/te1808>: Definitions 3–5, the induced decision rule of Section 2.2, and Theorem 1 with its proof.
