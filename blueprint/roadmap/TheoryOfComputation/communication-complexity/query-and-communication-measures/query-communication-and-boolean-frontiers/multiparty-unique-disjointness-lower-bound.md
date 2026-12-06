# Tight multiparty unique set-disjointness bound and $\Omega(n^{1 - 2/k})$ streaming space

In the $t$-player number-in-hand blackboard model, unique set disjointness $\mathrm{UDISJ}_{n, t}$ has randomized communication complexity $\Omega(n / t)$, yielding the tight $\Omega(n^{1 - 2/k})$ streaming space lower bound for $F_k$ ($k > 2$).

## Statement

Let $n \ge 1$, $t \ge 2$, and $0 \le \varepsilon < 1/2$. In the $t$-player number-in-hand blackboard communication model, each player $j \in \{1, \dots, t\}$ holds a subset $S_j \subseteq \{1, \dots, n\}$ under the promise that either the sets are pairwise disjoint ($S_j \cap S_{j'} = \emptyset$ for all $j \ne j'$) or there is a unique element $a \in \{1, \dots, n\}$ lying in $\bigcap_{j=1}^t S_j$ while all sets are pairwise disjoint outside $\{a\}$. Then

$$
R_{\varepsilon}(\mathrm{UDISJ}_{n, t}) = \Omega(n / t).
$$

Consequently, for every fixed real $k > 2$, every single-pass (and constant-pass) randomized streaming algorithm computing a constant-factor approximation to the $k$-th frequency moment $F_k$ on streams over $\{1, \dots, n\}$ requires $\Omega(n^{1 - 2/k})$ bits of space (sharpening Alon–Matias–Szegedy's $\Omega(n^{1 - 5/k})$ bound for $k \ge 6$).

## Expansion

Decompose the Gronemeier / Jayram proof and streaming corollary into four modules:

1. *Number-in-hand blackboard model and collapsing partition*: define $t$-player conditional information cost under the star-shaped collapsing distribution for $\mathrm{UDISJ}_{n, t}$.
2. *Direct sum for $t$-player $\mathrm{AND}_t$*: reduce $R_{\varepsilon}(\mathrm{UDISJ}_{n, t})$ to $n$ times the $t$-player information cost of $\mathrm{AND}_t$.
3. *Hellinger-distance lower bound for $\mathrm{AND}_t$*: prove $\mathrm{IC}(\mathrm{AND}_t) = \Omega(1/t)$ via multi-party cut-and-paste and Jensen's inequality.
4. *Streaming reduction*: set $t = \lceil (2n)^{1/k} \rceil$; a $p$-pass $s$-bit algorithm for $F_k$ yields a $p t s$-bit protocol for $\mathrm{UDISJ}_{n, t}$, forcing $p t s = \Omega(n/t)$ and hence $s = \Omega(n / (p t^2)) = \Omega(n^{1 - 2/k} / p)$.

## Depends on

- [Set intersection function](../../randomized-communication-protocols/disj-fn.md)
- [Randomized streaming algorithm with $s$ bits of memory](../../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency moment of a stream](../../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/freq-moment.md)

## Proof depends on

- [BJKS information-complexity direct-sum lower bound for disjointness](bjks-information-complexity-disjointness.md)
- [Randomized streaming algorithm with $s$ bits of memory](../../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency moment of a stream](../../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/freq-moment.md)

## Background

- [Polynomial space for approximating $F_k$, $k \ge 6$](../../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/space-lower-bound-freq-moment.md): Earlier Alon–Matias–Szegedy lower bound $\Omega(n^{1 - 5/k})$ for $k \ge 6$.

## Sources

- A. Gronemeier, "Asymptotically optimal lower bounds on the NIH-multi-party information complexity of the AND-function and disjointness", *Proceedings of STACS 2009*, LIPIcs 3, pp. 505–516, 2009, [https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2009.1846](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2009.1846).
- T. S. Jayram, "Hellinger strikes back: a note on the multi-party information complexity of AND", *Proceedings of APPROX–RANDOM 2009*, LNCS 5687, pp. 562–573, 2009, [https://doi.org/10.1007/978-3-642-03685-9_42](https://doi.org/10.1007/978-3-642-03685-9_42).
