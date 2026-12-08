# Threshold of the non-adaptive contact process

This page concerns the contact process (SIS infection) on the dynamic Erdős–Rényi graph, where every vertex rewires its edges at a constant rate whatever the infection does. It asks, when rewiring is fast, for which values of the infection rate times the mean degree an infection started at one vertex reaches a positive fraction of the vertices.

**Model.** Vertices $[N] = \{1, \dots, N\}$; parameters: mean degree $\beta > 0$, infection rate $\lambda > 0$, rewiring rate $\kappa \ge 0$. Each infected vertex infects each current neighbour at rate $\lambda$ and recovers at rate $1$ (SIS infection, no immunity). The graph starts as an Erdős–Rényi graph with edge probability $\beta/N$. When a vertex *updates*, it deletes all its edges and reconnects to every other vertex independently with probability $\beta/N$. In the *non-adaptive contact process*, every vertex updates at rate $\kappa$ (the dynamic Erdős–Rényi graph, stationary in law).

**Notation.** $\xi_t \subseteq [N]$ is the set of infected vertices at time $t$, and $I_\infty^{(N)}$ is the set of vertices ever infected. The sequence $(|I_\infty^{(N)}|)_N$ is *tight* if for every $\delta > 0$ there is a number $M$ with $P(|I_\infty^{(N)}| > M) < \delta$ for all $N$. With $|\xi_0| = 1$, the family is *subcritical* if $P(|I_\infty^{(N)}| > \varepsilon N) \to 0$ for every $\varepsilon > 0$, and *supercritical* if $\liminf_N P(|I_\infty^{(N)}| > \varepsilon N) > 0$ for some $\varepsilon > 0$.

**Theorem.** Consider the non-adaptive contact process started from $|\xi_0| = 1$. For $\kappa$ large enough, the process is subcritical (with tight $|I_\infty^{(N)}|$) if $\lambda\beta < 1$ and supercritical if $\lambda\beta > 1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the non-adaptive case fast rewiring decorrelates neighbourhoods, so the infection behaves like a branching process with mean $\lambda\beta$.

## Sources

- John Fernley, Peter Mörters and Marcel Ortgiese, "The contact process on a graph adapting to the infection", Stochastic Processes and their Applications 183 (2025), 104596, <https://doi.org/10.1016/j.spa.2025.104596>; numbering as in arXiv:2312.06251: Theorem 2.5.
