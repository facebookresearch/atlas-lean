# Dwork–Moses optimal simultaneous Byzantine agreement under crash failures in t + 1 − w rounds

In synchronous systems with reliable communication and at most t ≥ 1 crash failures, every failure pattern π has a waste w(π) with 0 ≤ w(π) ≤ t − 1 such that simultaneous Byzantine agreement takes exactly t + 1 − w(π) rounds: a knowledge-based protocol attains this in every run, and for t ≤ n − 2 no protocol decides earlier in any run.

**Theorem (Dwork and Moses, 1990).** Consider $n$ processors that communicate in synchronous rounds $1, 2, \dots$ over reliable links, time $k$ being the end of round $k$ and time $0$ the start; at most $t$ of them may fail, with $1 \le t \le n - 1$ (for $t = 0$ all processors decide at time $0$ in every run, and the statement below is not needed), and the only failures are crashes: a crashed processor sends no messages after it crashes, and in the round in which it crashes its messages reach an arbitrary subset of the processors. Simultaneous Byzantine agreement (SBA) on initial values $x_i \in \{0, 1\}$ requires that every nonfaulty processor irreversibly decide a value $y_i \in \{0, 1\}$, that all nonfaulty processors decide the same value, that they decide simultaneously (in the same round), and that if all initial values equal $x$ then the decision is $x$ (validity). A processor is *active* at time $k$ if it has not crashed by time $k$. For a run of the full-information protocol, in which every active processor sends its whole view to all processors in every round, let $N(k)$ be the number of processors whose failure is *discovered* by time $k$, that is, processors $j$ such that some active processor at time $k$ knows that $j$ has crashed (because it missed a message $j$ was required to send, or learned this from another processor); crashes that no active processor can yet detect are not counted. Let $d(k) = N(k) - k$. The *waste* $w(\pi)$ of a failure pattern $\pi$ is the largest $j$ such that the processors that are active can jointly (by pooling their knowledge, i.e. implicitly) know that $d(k) \ge j$ for some $k$, at some point of the run of the full-information protocol with failure pattern $\pi$; it does not depend on the initial values, and $0 \le w(\pi) \le t - 1$. Then:

1. if $t \le n - 1$, there is a $t$-resilient SBA protocol that, in every run with failure pattern $\pi$ (with at most $t$ failures), reaches SBA in exactly $t + 1 - w(\pi)$ rounds;
2. if $t \le n - 2$, then for every $t$-resilient SBA protocol and every run with initial configuration $\sigma$ and failure pattern $\pi$, SBA is not reached in fewer than $t + 1 - w(\pi)$ rounds.

Hence the protocol of item 1 is optimal in every run, not only in the worst case, and in some runs, where many failures are discovered early, it reaches SBA in as few as $2$ rounds. Here two runs are *indistinguishable* to a processor at time $k$ if its views (the sequence of messages it has received and its own initial value and identity) agree, which is weaker than identical global states.

## Expansion

The analysis uses the knowledge-based semantics of a system of runs: a fact is common knowledge at a point if all active processors know it, all know that all know it, and so on. A simultaneous action, in particular deciding $v$ in SBA, can be performed only when an appropriate fact about the initial values is common knowledge. In the full-information protocol, if by time $t + 1 - j$ it is common knowledge that $D \ge j$ (where $D(\ell) = \max_{k \le \ell} d(k)$), then a clean round, one in which no new failure is discovered, has occurred, and all active processors have an identical view of the initial configuration. The protocol of item 1 halts at the first time $\ell$ at which a processor knows $D \ge t + 1 - \ell$, deciding $0$ if it knows some initial value was $0$ and $1$ otherwise; Theorem 12 of the source shows this time is $t + 1 - w(\pi)$ for all correct processors and that the condition is then common knowledge.

For item 2, the source shows that before time $t + 1 - w$ no nontrivial fact about the initial configuration can be common knowledge, by chains of runs in which the views of the active processors agree, and that the waste of a run of any protocol is at most its waste under the full-information protocol with the same initial configuration and failure pattern.

Key unstated prerequisites needed before this node is ready for formalization:

- The synchronous model with crash failures, failure patterns, and $t$-uniform systems containing all runs with at most $t$ failures.
- Knowledge, implicit knowledge and common knowledge over a system of runs, and the theorem that simultaneous actions require common knowledge.
- The full-information protocol and processors' views, used to define the difference $d(k)$ and the waste $w(\pi)$.
- Clean rounds and the lemma that common knowledge of $D \ge j$ at time $t + 1 - j$ implies an identical view of the initial configuration.
- The comparison lemma between the waste of an arbitrary protocol and that of the full-information protocol.

## Depends on

- [Crash pattern](crash-pattern.md)
- [Synchronous protocol with crash failures](crash-protocol.md)
- [Consensus with $f$ crash failures needs $f + 1$ rounds](f-add-one-le-of-solves.md)

## Proof depends on

- [Crash pattern](crash-pattern.md)
- [Synchronous protocol with crash failures](crash-protocol.md)
- [Consensus with $f$ crash failures needs $f + 1$ rounds](f-add-one-le-of-solves.md)

## Sources

- Cynthia Dwork and Yoram Moses, "Knowledge and common knowledge in a Byzantine environment: Crash failures", *Information and Computation* 88(2), 1990, 156–186, [https://doi.org/10.1016/0890-5401(90)90014-9](https://doi.org/10.1016/0890-5401%2890%2990014-9) (characterization of SBA by waste).
- Cynthia Dwork and Yoram Moses, "Knowledge and Common Knowledge in a Byzantine Environment: Crash Failures", MIT Laboratory for Computer Science Technical Memo MIT/LCS/TM-300, July 1986, [https://hdl.handle.net/1721.1/149109](https://hdl.handle.net/1721.1/149109) (Section 1 for SBA; the definitions of difference and wastefulness, Lemma 11, Theorem 12 and Corollary 14; Theorem 16, Corollary 19 and Theorem 20 for optimality; Section 5 for the summary $0 \le w \le t - 1$; numbering of this version).
