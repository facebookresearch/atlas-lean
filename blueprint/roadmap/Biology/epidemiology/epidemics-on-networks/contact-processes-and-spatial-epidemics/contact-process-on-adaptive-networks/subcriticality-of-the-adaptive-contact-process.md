# Subcriticality of the adaptive contact process

This page concerns the contact process (SIS infection) on a random graph whose vertices rewire their edges only while they have an infected neighbour. It asks for which mean degree, infection rate and rewiring rate an infection started at one vertex stays small.

**Model.** Vertices $[N] = \{1, \dots, N\}$; parameters: mean degree $\beta > 0$, infection rate $\lambda > 0$, rewiring rate $\kappa \ge 0$. Each infected vertex infects each current neighbour at rate $\lambda$ and recovers at rate $1$ (SIS infection, no immunity). The graph starts as an Erdős–Rényi graph with edge probability $\beta/N$. When a vertex *updates*, it deletes all its edges and reconnects to every other vertex independently with probability $\beta/N$. In the *adaptive contact process*, a vertex updates at rate $\kappa$ only while at least one of its neighbours is infected, modelling individuals who cut their contacts around infection.

**Notation.** $\xi_t \subseteq [N]$ is the set of infected vertices at time $t$, and $I_\infty^{(N)}$ is the set of vertices ever infected. The sequence $(|I_\infty^{(N)}|)_N$ is *tight* if for every $\delta > 0$ there is a number $M$ with $P(|I_\infty^{(N)}| > M) < \delta$ for all $N$. With $|\xi_0| = 1$, the family is *subcritical* if $P(|I_\infty^{(N)}| > \varepsilon N) \to 0$ for every $\varepsilon > 0$.

**Theorem.** Consider the adaptive contact process started from $|\xi_0| = 1$. If $\lambda\beta < 0.21$ or $(2\beta - 1)\lambda < \kappa$, then $(|I_\infty^{(N)}|)_N$ is tight; in particular the process is subcritical.

## Depends on

None.

## Proof depends on

- [Galton–Watson extinction criterion](../../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Expansion

Because rewiring happens only near infection, the infection can suppress its own spread and standard monotone couplings fail. The proof approximates the early epidemic by a contact process on an evolving forest: the infected neighbourhood is locally a tree, and an update of a vertex starts a new tree rooted at that vertex. Treating each new tree as an offspring of the old one turns the process into a Galton–Watson tree, which survives if and only if its mean offspring number exceeds one. Bounding this mean from above gives the explicit condition for subcriticality.

## Sources

- John Fernley, Peter Mörters and Marcel Ortgiese, "The contact process on a graph adapting to the infection", Stochastic Processes and their Applications 183 (2025), 104596, <https://doi.org/10.1016/j.spa.2025.104596>; numbering as in arXiv:2312.06251: Theorem 2.4(a).
