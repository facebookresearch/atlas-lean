# Doty et al.: stable exact majority with O(log n) states in O(log n) time

A nonuniform population protocol with $O(\log n)$ states stably computes exact majority, deciding whether opinion $A$ or $B$ is more frequent or whether they tie, in $O(\log n)$ stabilization time in expectation and with high probability; for monotone, output-dominant stable protocols both bounds are optimal.

**Theorem (Doty, Eftekhari, Gąsieniec, Severson, Uznański and Stachowiak, 2021).** A *population protocol* is a pair $(\Lambda, \delta)$ of a finite state set and a transition function $\delta : \Lambda \times \Lambda \to \Lambda \times \Lambda$ (pairs without a listed transition interact without changing state); a *nonuniform* protocol may use a different $\Lambda$ and $\delta$ for each value of $\lceil \log n \rceil$, where $n$ is the population size and $\log = \log_2$. In *exact majority* the states are partitioned as $\Lambda = \Lambda_A \cup \Lambda_B \cup \Lambda_T$, two special input states $A, B$ are given, a valid initial configuration $i$ has every agent in $A$ or $B$, and its majority $M(i)$ is $A$ if $i(A) > i(B)$, $B$ if $i(A) < i(B)$ and $T$ if $i(A) = i(B)$. A configuration $o$ is *stable* with output $u$ if every agent of $o$ is in $\Lambda_u$ and every configuration reachable from $o$ has the same property; the protocol *stably computes majority* if from every configuration reachable from every valid initial configuration $i$ a stable configuration with output $M(i)$ is reachable. Populations have $n \ge 2$ agents. In each step an ordered pair of distinct agents is chosen uniformly at random, and the *stabilization time* is the number of interactions until a stable configuration with output $M(i)$ is reached, divided by $n$. Then there is a nonuniform population protocol using $O(\log n)$ states that stably computes majority with stabilization time $O(\log n)$, both in expectation and with high probability.

The source states that the protocol is monotone and output dominant, and that the $\Omega(\log n)$ state lower bound of Alistarh, Aspnes and Gelashvili, proved for monotone output-dominant protocols that stably compute majority in expected time $O(n^{1-c})$ for a constant $c > 0$, applies to this class; together with the trivial $\Omega(\log n)$ time bound for spreading information, this is the sense in which the protocol is time and space optimal. The lower bound concerns deciding between $A$ and $B$; the protocol's additional tie output $T$ only strengthens the task, so the comparison is between the protocol and that class, not an unconditional optimality.

## Expansion

Each agent starts with a bias of $+1$ (opinion $A$) or $-1$ (opinion $B$), so the population-wide sum $g$ of biases is the initial gap and the task is to decide the sign of $g$, or that $g = 0$. Transitions redistribute biases while keeping $g$ invariant: *cancel* reactions $+2^{-i}, -2^{-i} \to 0, 0$ and *split* reactions $\pm 2^{-i}, 0 \to \pm 2^{-(i+1)}, \pm 2^{-(i+1)}$, organized by a *fixed resolution clock*, a phase clock whose $\Theta(\log n)$ phases each last $\Theta(1)$ parallel time with high probability, which keeps the agents within one phase of each other. Biases range over $\{0, \pm \tfrac12, \pm \tfrac14, \dots, \pm 2^{-L}\}$ together with the initial $\pm 1$, with $L = \lceil \log_2 n \rceil$, which is where the nonuniform knowledge of $\lceil \log n \rceil$ and the $O(\log n)$ states enter. After $O(\log n)$ time, either all biases have cancelled, revealing a tie, or the majority sign has come to dominate and the majority opinion spreads to the whole population. Each agent also remembers its input. An agent that detects an inconsistency (a rare error event of the clock or of the cancellation stage) switches to a slow backup protocol that stably computes exact majority with tie detection from the remembered inputs; the switch spreads to all agents by epidemic, the main transitions no longer apply to agents in backup mode, and the backup then reaches and keeps the correct stable output on its own. Hence from every reachable configuration a correct stable configuration is reachable, and since errors are rare the backup does not affect the expected time.

Key unstated prerequisites needed before this node is ready for formalization:

- Nonuniform population protocols, the partition of states by output, stable configurations and stable computation of majority including ties.
- The bias representation with powers of two, the invariance of the total bias under cancel and split reactions, and the fixed resolution clock.
- The probabilistic analysis of the phases, with concentration bounds, giving $O(\log n)$ time with high probability and in expectation.
- Monotone and output-dominant protocols, for the optimality remark.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Doty, Mahsa Eftekhari, Leszek Gąsieniec, Eric Severson, Przemysław Uznański and Grzegorz Stachowiak, "A time and space optimal stable population protocol solving exact majority", *2021 IEEE 62nd Annual Symposium on Foundations of Computer Science (FOCS 2021)*, 2022, 1044–1055, [https://doi.org/10.1109/FOCS52979.2021.00104](https://doi.org/10.1109/FOCS52979.2021.00104) (main result; numbered locators on the next bullet).
- David Doty, Mahsa Eftekhari, Leszek Gąsieniec, Eric Severson, Przemysław Uznański and Grzegorz Stachowiak, "A time and space optimal stable population protocol solving exact majority", arXiv version, [https://arxiv.org/abs/2106.10201v2](https://arxiv.org/abs/2106.10201v2) (model in Section 2; Theorem 3.1 in Section 3; optimality discussion in Section 1.2).
- Dan Alistarh, James Aspnes and Rati Gelashvili, "Space-Optimal Majority in Population Protocols", *Proceedings of the Twenty-Ninth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2018)*, 2018, 2221–2239, [https://doi.org/10.1137/1.9781611975031.144](https://doi.org/10.1137/1.9781611975031.144) (the state lower bound for monotone output-dominant stable majority protocols, used for comparison).
