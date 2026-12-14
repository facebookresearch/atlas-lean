# Chandra–Hadzilacos–Toueg: every failure detector that solves consensus can emulate the eventual leader $\Omega$

In an asynchronous message-passing system with crash failures, any failure detector usable to solve consensus can be transformed by a distributed algorithm into the eventual leader detector $\Omega$, hence into $\Diamond\mathcal W$; with a correct majority, $\Diamond\mathcal W$ is the weakest failure detector for consensus.

**Theorem (Chandra, Hadzilacos and Toueg, 1996).** Consider a finite set $\Pi$ of $n$ processes that communicate by message passing with arbitrary but finite delays: every message sent to a correct process is eventually received, and every correct process takes infinitely many steps. A *failure pattern* $F$ assigns to each time $t \in \mathbb N$ of a global clock, unavailable to the processes, the set $F(t)$ of processes crashed by time $t$, nondecreasing in $t$ and with at least one correct process; an *environment* $\mathcal E$ is a set of failure patterns. A *failure detector* $\mathcal D$ maps each failure pattern to a set of histories $H : \Pi \times \mathbb N \to R_{\mathcal D}$, with an arbitrary range $R_{\mathcal D}$, the value $H(p, t)$ being what $p$ sees when it queries $\mathcal D$ at time $t$. $\mathcal D$ *can be used to solve consensus* in $\mathcal E$ if some algorithm using $\mathcal D$ satisfies, in every run with a failure pattern in $\mathcal E$, binary consensus: every correct process eventually decides, decisions are irrevocable, no two correct processes decide differently, and a decided value was proposed by some process. $\mathcal D'$ is *reducible* to $\mathcal D$ in $\mathcal E$ if a distributed algorithm using $\mathcal D$ maintains at each process a variable whose history is, in every such run, a history of $\mathcal D'$. The detector $\Omega$ outputs one process at each process and time, and for every failure pattern there is a time after which all correct processes always output the same correct process. The detector $\Diamond\mathcal W$ outputs sets of suspected processes such that eventually every crashed process is permanently suspected by some correct process, and eventually some correct process is never suspected by any correct process. Then:

- for every environment $\mathcal E$, if $\mathcal D$ can be used to solve consensus in $\mathcal E$, then $\Omega$ is reducible to $\mathcal D$ in $\mathcal E$;
- for every environment, $\Diamond\mathcal W$ is reducible to $\Omega$, so every failure detector that can be used to solve consensus in $\mathcal E$ can emulate $\Diamond\mathcal W$ in $\mathcal E$;
- for every environment in which at most $f$ processes crash and $n > 2f$, $\Diamond\mathcal W$ is the weakest failure detector that can be used to solve consensus: it can be used to solve consensus there (by the algorithm of Chandra and Toueg), and it is reducible to every failure detector that can. This majority-case sufficiency is the part already present on the main graph; the new content of this page is the reduction of the first item, which holds in arbitrary environments.

## Expansion

The reduction from $\Omega$ to $\Diamond\mathcal W$ is immediate: each process suspects every process other than the one it currently trusts. The core is the reduction algorithm that turns any $\mathcal D$ used by a consensus algorithm $A$ into $\Omega$. Processes repeatedly query $\mathcal D$ and exchange the values they see, building a growing directed acyclic graph that samples the failure detector history together with temporal precedence between samples. From this graph each process simulates runs of $A$ in a forest of simulated schedules, one tree for each of the initial configurations $I_0, \dots, I_n$, where $I_i$ gives input $1$ to the first $i$ processes and $0$ to the others; the decisions of the simulated runs tag the vertices with valences. Deciding valences uses the decision gadgets of the source, *forks* (a vertex with two children of different single valences reached by steps of the same process) and *hooks* (a vertex whose children reached by two different processes have different valences); every such gadget identifies a process that the reduction can safely trust. There is a critical index $i$: either the roots for $I_{i-1}$ and $I_i$ have different single valences, and then $p_i$ is correct, or the tree for $I_i$ has a bivalent root, and a bivalent vertex whose $0$-valent and $1$-valent descendants differ only by steps of one process identifies that process as correct. All correct processes eventually extract the same correct process from their finite approximations of the limit graph, which yields $\Omega$.

Key unstated prerequisites needed before this node is ready for formalization:

- The formal model of runs with failure patterns, failure detector histories with arbitrary ranges, and reductions between failure detectors.
- The algorithm of Chandra and Toueg that solves consensus with $\Diamond\mathcal W$ when $n > 2f$.
- The sampling DAG and its limit graph, the simulation forest of runs of the consensus algorithm, and valence tags on its vertices.
- The lemmas guaranteeing a critical vertex in the limit and the extraction of a common correct process from it.

## Depends on

- [Failure detector classes](../failure-detector-classes.md)
- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Failure-detector consensus requires a correct majority](failure-detector-consensus-requires-a-correct-majority.md)

## Proof depends on

- [Failure detector classes](../failure-detector-classes.md)
- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Failure-detector consensus requires a correct majority](failure-detector-consensus-requires-a-correct-majority.md)
- [Bivalent state](../../flp-impossibility/bivalent.md)

## Sources

- Tushar Deepak Chandra, Vassos Hadzilacos and Sam Toueg, "The weakest failure detector for solving consensus", *Journal of the ACM* 43(4), 1996, 685–722, [https://doi.org/10.1145/234533.234549](https://doi.org/10.1145/234533.234549) (Section 2 for the model, Section 3 for consensus and Section 4 for reducibility; Section 5 for the definition of $\Omega$, Theorem 5.1 ($\Diamond\mathcal W$ reducible to $\Omega$), Theorem 5.2 ($\Omega$ reducible to any failure detector that can be used to solve consensus), Corollary 5.3 and Theorem 5.4 (weakest failure detector when $n > 2f$); Section 6 for the reduction algorithm).
