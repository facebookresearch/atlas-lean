# Suspect forwarding transforms weak completeness into strong completeness

Let $D$ be a [failure detector](../detector.md) on a finite set of processes. In [suspect forwarding](../forwarding.md), each process repeatedly sends the set of processes that its local module of $D$ suspects to every process and, upon receiving $(q, \mathit{suspects}_q)$, updates its output to $(\mathit{output} \cup \mathit{suspects}_q) \setminus \{q\}$. The [emulated detector](../emulated.md) has as histories, for a failure pattern $F$, the output histories of the [runs](../is-run.md) of this algorithm for $F$ and a history of $D$ for $F$, in an [asynchronous message-passing system](../../distributed-execution-models/asynchronous-message-passing-systems.md) whose runs deliver messages fairly among correct processes. Then:

1. if $D$ satisfies [weak completeness](../weak-completeness.md), the emulated detector satisfies [strong completeness](../strong-completeness.md);
2. if $D$ satisfies [strong](../strong-accuracy.md), [weak](../weak-accuracy.md), [eventual strong](../eventual-strong-accuracy.md) or [eventual weak](../eventual-weak-accuracy.md) accuracy, so does the emulated detector;
3. if $D$ is in the [class](../failure-detector-classes.md) $\mathcal Q$, $\mathcal W$, $\Diamond\mathcal Q$ or $\Diamond\mathcal W$, the emulated detector is in $\mathcal P$, $\mathcal S$, $\Diamond\mathcal P$ or $\Diamond\mathcal S$, respectively.

## Sources

- Tushar Deepak Chandra and Sam Toueg, "Unreliable Failure Detectors for Reliable Distributed Systems", Journal of the ACM 43(2) (1996), 225–267, Section 3: Figure 3, the properties P1–P3, Lemmas 3.1–3.3 and Theorem 3.4. The source proves P1–P3 for every run and states part 3 as the reducibility relations $\mathcal Q \succeq \mathcal P$, $\mathcal W \succeq \mathcal S$, $\Diamond\mathcal Q \succeq \Diamond\mathcal P$ and $\Diamond\mathcal W \succeq \Diamond\mathcal S$; parts 1 and 2 are the steps of its proof.
