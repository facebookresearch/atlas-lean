# Berenbrink–Giakkoupis–Kling: leader election in population protocols with Θ(log log n) states in O(log n) expected time

There is a nonuniform population protocol that, with probability 1, elects a stable unique leader using Θ(log log n) states per agent and O(n log n) interactions in expectation, that is O(log n) expected parallel time; each bound matches a known lower bound under that lower bound's own hypotheses.

**Theorem (Berenbrink, Giakkoupis and Kling, 2020).** Consider population protocols on $n \ge 2$ agents in which a scheduler repeatedly picks an ordered pair (initiator, responder) of distinct agents uniformly at random to interact, and both update their states by the protocol's transition function, which may treat initiator and responder differently. The protocol may be nonuniform: its state set and transitions may depend on $n$, through an approximation of $\log \log n$ known to all agents. In *leader election* all agents start from the same state; a configuration has a *stable leader* if it and every configuration reachable from it have exactly one agent in a leader state. There is a leader election population protocol that, for every $n \ge 2$, uses $\Theta(\log \log n)$ states per agent, reaches a configuration with a stable leader with probability $1$, and does so within $O(n \log n)$ interactions in expectation, that is $O(\log n)$ expected parallel time to a stable leader.

For comparison, and under their own hypotheses: every protocol needs $\Omega(\log n)$ expected parallel time to elect a stable leader (Sudo and Masuzawa); and every monotone protocol with at most $\tfrac12 \log \log n$ states needs time $\Omega(n / \mathrm{polylog}\, n)$ (Alistarh, Aspnes, Eisenstat, Gelashvili and Rivest), so among monotone protocols running in polylogarithmic time $\Theta(\log \log n)$ states are necessary. The state optimality is relative to that monotone class, not unconditional.

## Expansion

Fast leader election protocols with few states repeatedly shrink a set of candidate agents while keeping the population loosely synchronized by a phase clock. The key new component of this protocol is a simple procedure that, given an initial set of $s = O(n^{\epsilon})$ selected agents, efficiently produces a set of $\mathrm{poly}(\log n)$ selected agents: unlike earlier approaches, which shrink the initial set monotonically, it first grows the set in a controlled way to a specific size independent of $s$, and only then shrinks it to polylogarithmic size. Further stages reduce the polylogarithmic set to a single leader. Since the expected time to reach a configuration with a stable leader is finite, such a configuration is reached with probability $1$.

Key unstated prerequisites needed before this node is ready for formalization:

- Population protocols with a uniformly random ordered-pair scheduler, initiator/responder asymmetry and nonuniform knowledge of $\log\log n$.
- Stable leader configurations and the expected time to reach them.
- Phase clocks and the grow-then-shrink candidate selection procedure.
- Finite expected hitting time of the set of stable-leader configurations, which implies hitting it with probability $1$.

## Depends on

None.

## Proof depends on

- [Alistarh–Aspnes–Eisenstat–Gelashvili–Rivest time–space trade-offs for leader election and majority](alistarh-et-al-time-space-majority.md)

## Sources

- Petra Berenbrink, George Giakkoupis and Peter Kling, "Optimal time and space leader election in population protocols", *Proceedings of the 52nd Annual ACM SIGACT Symposium on Theory of Computing (STOC 2020)*, 2020, 119–129, [https://doi.org/10.1145/3357713.3384312](https://doi.org/10.1145/3357713.3384312) (the protocol and its state and expected-time bounds, stated in the abstract).
- Yuichi Sudo and Toshimitsu Masuzawa, "Leader Election Requires Logarithmic Time in Population Protocols", *Parallel Processing Letters* 30(1), 2020, 2050005, [https://doi.org/10.1142/s012962642050005x](https://doi.org/10.1142/s012962642050005x) (the $\Omega(\log n)$ expected-time lower bound, used for comparison).
- Dan Alistarh, James Aspnes, David Eisenstat, Rati Gelashvili and Ronald L. Rivest, "Time-space trade-offs in population protocols", *Proceedings of the Twenty-Eighth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2017)*, 2017, 2560–2579, [https://doi.org/10.1137/1.9781611974782.169](https://doi.org/10.1137/1.9781611974782.169) (the state lower bound for monotone protocols, used for comparison).
