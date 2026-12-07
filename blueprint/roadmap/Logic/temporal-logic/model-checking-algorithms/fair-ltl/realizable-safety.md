# Realizable fairness preserves linear-time safety

Let $T$ be a state-labelled transition system without terminal states, with labelling $L$ into $2^{AP}$, and let $A$ be a conjunction of [LTL fairness constraints](fair-satisfaction.md). A state is reachable when it is [reachable from an initial state](../../../../ComputerScience/formal-verification/refinement-and-safety-verification/safety-verification/part-02/reachable-from.md) by a finite path fragment of zero or more transitions, so every initial state is reachable. $A$ is *realizable* for $T$ when every reachable state $s$ begins a fair path, a path $s=s_0s_1\dots$ on which $A$ holds. The trace of a path $s_0s_1\dots$ is its label word $L(s_0)L(s_1)\dots\in(2^{AP})^\omega$. A safety property is a set $P$ of infinite words over $2^{AP}$ such that every word outside $P$ has a *bad prefix*: a finite prefix none of whose infinite extensions lies in $P$. If $A$ is realizable for $T$, then the traces of all initial paths of $T$ lie in $P$ if and only if the traces of all **fair** initial paths do. The safety property need not be expressible in LTL.

The implication from all initial paths to fair initial paths holds without realizability.

## Depends on

- [Fair initial paths and fair LTL satisfaction](fair-satisfaction.md)
- [Reachable From](../../../../ComputerScience/formal-verification/refinement-and-safety-verification/safety-verification/part-02/reachable-from.md)

## Proof depends on

- [Always eventually means infinitely often](../../linear-temporal-logic/always-eventually-iff.md)
- [Eventually always means from some point on](../../linear-temporal-logic/eventually-always-iff.md)
- [Run semantics of LTL is word semantics](../../the-run-semantics-of-ltl-agrees-with-the-word-se/satisfies-iff-word-satisfies.md)

The forward implication is immediate. For the converse, let $\pi=s_0s_1\dots$ be an initial path whose trace lies outside $P$, and let a bad prefix of that trace have $n\ge 0$ letters, $L(s_0)\dots L(s_{n-1})$. The state $s_n$ is reachable, so a fair path $\rho$ begins at $\rho_0=s_n$. Splice at index $n$: let $\pi'_i=s_i$ for $i<n$ and $\pi'_i=\rho_{i-n}$ for $i\ge n$. This is an initial path: its step from $s_{n-1}$ to $\rho_0=s_n$ is a step of $\pi$, and for $n=0$ it is $\rho$, which begins at the initial state $s_0$. The splice keeps one copy of $s_n$ at the junction, the first state of $\rho$; repeating it there would need a self-loop at $s_n$. The trace of $\pi'$ begins with the bad prefix, so it lies outside $P$. Finally $\pi'$ is fair because its suffix from index $n$ is $\rho$ and each constraint of the stated family holds on a path exactly when it holds on its suffixes: read on the run as an ω-word, $\mathbf G\mathbf F C$ says that $C$ holds at infinitely many positions and $\mathbf F\mathbf G B$ that $B$ holds at every position from some point on, and neither depends on finitely many first positions.

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, §3.5.3, Definition 3.54 and Theorem 3.55: the action-based version and its finite-prefix proof. The state-based LTL version above is stated in the lecture below.
- J.-P. Katoen, [*Model Checking*, Lecture 14: Fairness](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019-lecture14-slides.pdf), RWTH Aachen, 2019, slide 19 “Realisable Fairness” (fair paths from every reachable state), slide 20 “The Fairness Suffix Property” (suffixes of a fair path, and a finite path extended by a fair path, are fair) and slide 21 “Realisable Fairness and Safety”; [Lecture 3, Safety and Liveness Properties](https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec3.pdf), slide 5 (traces of transition systems without terminal states) and slide 22 (safety properties and bad prefixes).
