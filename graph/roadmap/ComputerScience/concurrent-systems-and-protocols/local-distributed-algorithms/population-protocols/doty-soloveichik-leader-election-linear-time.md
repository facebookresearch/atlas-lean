# Doty–Soloveichik: stable leader election in population protocols requires linear time

Every population protocol with a constant number of states and a deterministic transition function that, from n agents in one identical state, reaches with probability 1 a configuration with a stable unique leader needs Ω(n) expected parallel time, that is Ω(n²) expected interactions, to reach such a configuration.

**Theorem (Doty and Soloveichik, 2018).** A *population protocol* $P = (\Lambda, \delta)$ consists of a finite set $\Lambda$ of states, the same for all population sizes, and a transition function $\delta : \Lambda \times \Lambda \to \Lambda \times \Lambda$. A configuration is a vector $c \in \mathbb{N}^{\Lambda}$ of state counts with $\|c\| = \sum_s c(s)$ agents; applying a transition $r_1, r_2 \to p_1, p_2$ requires $c(r_1) \ge 1$ and $c(r_2) \ge 1$, and $c(r_1) \ge 2$ if $r_1 = r_2$ (two distinct agents), and decrements the counts of $r_1, r_2$ and increments those of $p_1, p_2$. Populations have $n \ge 2$ agents (there are no self-interactions). In each step an ordered pair of distinct agents is chosen uniformly at random among the $n(n-1)$ ordered pairs and the transition $\delta$ is applied to their states, and the *parallel time* to reach a set of configurations is the expected number of interactions until it is reached, divided by $n$. Fix an initial state $x$ and a leader state $\ell$, and let $i_n$ be the configuration with $i_n(x) = n$ and $i_n(s) = 0$ for $s \ne x$. A configuration $y$ has a *stable leader* if every configuration $y'$ reachable from $y$, including $y$ itself, has $y'(\ell) = 1$; let $Y$ be the set of such configurations. The protocol *stably elects a leader in time $t(n)$* if for every $n \ge 2$ the expected parallel time to reach $Y$ from $i_n$ is at most $t(n)$. Reaching $Y$ (entering a configuration with a stable leader) is distinct from first reaching a configuration with exactly one agent in state $\ell$, which may happen earlier. If a population protocol stably elects a leader in time $t(n)$, then

$$
t(n) = \Omega(n).
$$

Here $t(n) = \Omega(n)$ means that there is a constant $c > 0$ with $t(n) \ge cn$ for all sufficiently large $n$. The protocol with the single transition $\ell, \ell \to \ell, f$ (with $x = \ell$) stably elects a leader in $O(n)$ time, so the bound is tight. The source also discusses transition relations with several possible outcomes; for those an expected time is defined only once the choice among outcomes is specified (for example, uniformly at random), and that extension is not part of this statement.

## Expansion

The proof derives the theorem from a more general statement about protocols that stabilize, with respect to a set $Q$ of transitions (here those that change the count of $\ell$), from dense initial configurations. A density theorem shows that from $i_n$ the protocol reaches with high probability a configuration in which every state it can produce has count growing linearly in $n$. If the protocol stabilized in expected time $o(n)$, then from such configurations there would be transition sequences to stable configurations without $O(1)$-bottleneck transitions, transitions whose two reacting states both have constant count, because each such transition costs $\Omega(n)$ expected parallel time. A transition ordering lemma and surgery on these bottleneck-free sequences, applied to a doubled population, then produce a reachable stable configuration in which every state whose count is bounded in stable configurations has count $0$; for leader election this is a stable configuration with no agent in state $\ell$, a contradiction. The same argument gives $\Omega(n)$ time when a set of leader states replaces the single state $\ell$.

Key unstated prerequisites needed before this node is ready for formalization:

- Configurations, reachability, the uniformly random scheduler and parallel time as expected interactions divided by $n$.
- Stable configurations and the equivalence between stable election with probability $1$ and reachability of $Y$ from every reachable configuration.
- The density theorem for population protocols with a constant number of states started from dense configurations.
- Bottleneck transitions, the transition ordering lemma, and the surgery on transition sequences.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Doty and David Soloveichik, "Stable leader election in population protocols requires linear time", Distributed Computing 31(4) (2018), 257–271, [https://doi.org/10.1007/s00446-016-0281-z](https://doi.org/10.1007/s00446-016-0281-z) (main theorem; numbered locators on the next bullet).
- David Doty and David Soloveichik, "Stable leader election in population protocols requires linear time", arXiv version, [https://arxiv.org/abs/1502.04246v4](https://arxiv.org/abs/1502.04246v4) (Definition 3.3 and Theorem 3.4 in Section 3.1; proof via Theorem 3.8, proved in Section 5).
