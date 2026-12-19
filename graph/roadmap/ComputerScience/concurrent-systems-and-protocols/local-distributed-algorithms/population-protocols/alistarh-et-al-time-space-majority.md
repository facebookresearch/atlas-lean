# Alistarh–Aspnes–Eisenstat–Gelashvili–Rivest time–space trade-offs for leader election and majority

Population protocols with at most $\tfrac12 \log \log n$ states need $\Omega(n / \mathrm{polylog}\, n)$ expected parallel time to stably elect a leader or to compute exact majority with small initial advantage, while protocols with $O(\log^2 n)$ states solve both tasks in polylogarithmic time.

**Theorem (Alistarh, Aspnes, Eisenstat, Gelashvili and Rivest, 2017).** A *population protocol* is a sequence $P_2, P_3, \dots$ where $P_n = (\Lambda_n, I_n, \delta_n, \gamma_n)$ gives, for $n$ agents, a finite state set $\Lambda_n$, a set $I_n$ of allowed initial configurations, a transition function $\delta_n : \Lambda_n \times \Lambda_n \to \Lambda_n \times \Lambda_n$ and an output map $\gamma_n$; in each step an ordered pair of distinct agents is chosen uniformly at random among all $n(n-1)$ such pairs and updated by $\delta_n$ (initiator first). The protocol is *monotonic* if $|\Lambda_i| \le |\Lambda_{i+1}|$ for all $i$ and $P_i = P_j$ whenever $|\Lambda_i| = |\Lambda_j|$; it is *input-additive* if, whenever $|\Lambda_n| = |\Lambda_{2n}|$, doubling every count of a valid initial configuration of $n$ agents gives a valid initial configuration of $2n$ agents. An initial configuration is *fully dense* if each initial state present has count at least $n/M$ for a constant $M > 1$. For leader election (one initial state) and for majority, monotonic protocols are automatically input-additive and their initial configurations of the kind considered are fully dense. In *leader election* all $n$ agents start in one state and a configuration has a *stable leader* if every configuration reachable from it has exactly one agent whose state outputs Win, all others outputting Lose; in *exact majority* each agent starts in state $A_n$ or $B_n$, the counts $a$ and $b$ satisfying $|a - b| = \epsilon n \ge 1$ (no tie) with each count at least a constant fraction of $n$, and a stable correct configuration is one from which every reachable configuration has all agents outputting the initial majority. The *stabilization time* is the expected number of interactions until such a stable configuration is reached, divided by $n$.

1. Every monotonic population protocol that, with $|\Lambda_n| \le \tfrac12 \log \log n$ states for all sufficiently large $n$, stably elects at least one and at most $\ell(n) \ge 1$ leaders, has expected stabilization time that is not $o$ of the following bound, that is, at least a positive constant times it for infinitely many $n$ (the proof produces hard sizes $m$ with $|\Lambda_m| = \dots = |\Lambda_{3m}|$, which exist because $|\Lambda_n| \le \tfrac12 \log\log n$, not because of monotonicity):

$$
\Omega\left( \frac{n}{144^{|\Lambda_n|} \cdot |\Lambda_n|^6 \cdot \ell(n)^2} \right).
$$

2. Every monotonic population protocol that, with $|\Lambda_n| \le \tfrac12 \log \log n$ states for all sufficiently large $n$, stably computes the correct majority decision for initial configurations with majority advantage $\epsilon n = |a - b| \ge 1$ has expected stabilization time that is not $o$ of

$$
\Omega\left( \frac{n}{36^{|\Lambda_n|} \cdot |\Lambda_n|^6 \cdot \max(2^{|\Lambda_n|}, \epsilon n)^2} \right).
$$

3. There are protocols with $O(\log^2 n)$ states for exact majority (Split-Join), stabilizing in $O(\log^3 n)$ parallel time in expectation and with high probability, and for leader election (Lottery-Election), stabilizing in $O(\log^{5.3} n \log \log n)$ expected parallel time and $O(\log^{6.3} n)$ parallel time with high probability.

With $|\Lambda_n| \le \tfrac12 \log \log n$, the factor $144^{|\Lambda_n|} |\Lambda_n|^6$ is polylogarithmic in $n$, so part 1 with $\ell(n) = 1$ gives an $\Omega(n / \mathrm{polylog}\, n)$ lower bound.

## Expansion

The lower bounds generalize the bottleneck argument of Doty and Soloveichik to state spaces that grow with $n$. A density lemma, proved with the method of bounded differences, shows that with at most $\tfrac12 \log \log n$ states, from a fully dense initial configuration the protocol reaches, with probability at least $1 - n^{-0.99}$, a configuration in which every producible state (every state that occurs in some configuration reachable from a valid initial configuration; unreachable states are excluded) has count at least $n^{0.99}$. If stabilization were faster than the bound, a bottleneck-free transition sequence would lead from there to a stable output configuration, and a transition ordering lemma enables surgeries showing that, for the hard sizes $m$, from a doubled initial configuration of $2m$ agents one can reach a configuration in which all agents are in states of large count. For such $m$ the protocols $P_m, \dots, P_{3m}$ coincide: the state bound forces $|\Lambda_m| = \dots = |\Lambda_{3m}|$ for infinitely many $m$ (otherwise $|\Lambda_n|$ would grow at least logarithmically), and monotonicity then makes the protocols equal. In leader election the high-count states cannot be leader states, and any configuration reachable from it still has no leader, so the protocol never stabilizes; in majority the erased low-count states are those able to sway the decision, giving a wrong output. The algorithms use synthetic coins extracted from the random scheduler and, for majority, a quantized averaging of opinions encoded as powers of two.

Key unstated prerequisites needed before this node is ready for formalization:

- Population protocols whose state space depends on $n$, monotonic and input-additive protocols, configurations, reachability and stabilization time.
- The density lemma for protocols with $|\Lambda_n| \le \tfrac12 \log \log n$, via the bounded-differences inequality.
- Bottleneck transitions, the transition ordering lemma and the surgery claims, as in the constant-state case.
- For part 3, synthetic coins and the analyses of Split-Join and Lottery-Election.

## Depends on

None.

## Proof depends on

- [Doty–Soloveichik: stable leader election in population protocols requires linear time](doty-soloveichik-leader-election-linear-time.md)
- [Azuma's inequality](../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)

## Sources

- Dan Alistarh, James Aspnes, David Eisenstat, Rati Gelashvili and Ronald L. Rivest, "Time-space trade-offs in population protocols", Proceedings of the Twenty-Eighth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2017), SIAM (2017), 2560–2579, [https://doi.org/10.1137/1.9781611974782.169](https://doi.org/10.1137/1.9781611974782.169) (main results; numbered locators on the next bullet).
- Dan Alistarh, James Aspnes, David Eisenstat, Rati Gelashvili and Ronald L. Rivest, "Time-space trade-offs in population protocols", arXiv version, [https://arxiv.org/abs/1602.08032v7](https://arxiv.org/abs/1602.08032v7) (model in Section 2; Theorem 3.1 and Corollary 3.2 in Section 3 for part 1; Corollary A.8 in the appendix for part 2; Section 1 and Figure 1 for part 3).
