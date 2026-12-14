# Brookes–Hoare–Roscoe: the failures model of CSP

The failures-divergences model of CSP is fully abstract for a single test: two finitely nondeterministic processes over a finite alphabet have the same failures and divergences exactly when no context can make one of them immediately deadlock or diverge but not the other.

**Theorem (Roscoe, 1997; model of Brookes, Hoare and Roscoe, 1984, and Brookes and Roscoe, 1985).** Fix a finite alphabet $\Sigma$ of visible events, a termination signal $\checkmark \notin \Sigma$ and $\Sigma^{\checkmark} = \Sigma \cup \{\checkmark\}$. Consider the finitely nondeterministic closed terms of CSP: those involving no nondeterministic choice over an infinite set, no hiding of an infinite set and no infinite-to-one renaming. Each such term $P$ has, computed from its operational semantics, a set $\mathrm{divergences}(P)$ of traces after which it can perform an infinite sequence of internal steps, closed under extension, and the set $\mathrm{failures}_\bot(P) = \mathrm{failures}(P) \cup \{ (s, X) \mid s \in \mathrm{divergences}(P) \}$, where $\mathrm{failures}(P)$ is the set of stable failures: $(s, X)$ with $X \subseteq \Sigma^{\checkmark}$ such that after the trace $s$ the process can reach a stable state (one with no internal and no termination step) offering no event of $X$, together with the pairs that the standard termination conventions add for a process that can perform $\checkmark$; its value in the failures-divergences model $\mathcal{N}$ is $(\mathrm{failures}_\bot(P), \mathrm{divergences}(P))$. Say that $P$ *fails the test* $T_3$ if it can immediately diverge or immediately deadlock, that is, if $\langle \rangle \in \mathrm{divergences}(P)$ or $(\langle \rangle, \Sigma^{\checkmark}) \in \mathrm{failures}(P)$. Then for all finitely nondeterministic closed terms $P$ and $Q$, $P$ and $Q$ have the same value in $\mathcal{N}$ if and only if, for every context $C[\cdot]$ of finitely nondeterministic CSP, $C[P]$ fails $T_3$ exactly when $C[Q]$ fails $T_3$. Equivalently, equality in $\mathcal{N}$ is the coarsest congruence on these terms that determines whether a process fails $T_3$.

## Expansion

The two components are needed separately: divergence is recorded in its own set, and the failures component is saturated so that after a divergent trace every refusal is present, because $\mathcal{N}$ treats divergence as catastrophic. Refusals are recorded only at stable states. The resulting refinement preorder is reverse inclusion of both components; the theorem itself is about equality, and monotonicity of the operators gives only the direction from refinement to the corresponding implication between test failures.

Soundness, that equal values cannot be separated, follows from compositionality of the denotational semantics over $\mathcal{N}$ together with its congruence with the operational semantics for finitely nondeterministic terms, since whether a process fails $T_3$ is read off its value. Completeness constructs separating contexts: for a trace or divergence present in one value only, a context that runs the process against a trace-following process with the events hidden can diverge immediately exactly when the trace is present; for a failure $(s, X)$ present in one value only, a context built with one-to-many renaming and a counter process deadlocks immediately exactly when the process has that failure. Finiteness of $\Sigma$ is used to build these contexts within finitely nondeterministic CSP.

Key unstated prerequisites needed before this node is ready for formalization:

- The operational semantics of CSP and the extraction of traces, stable failures and divergences.
- The failures-divergences model with its closure conditions, divergence saturation and refinement order.
- Compositionality and monotonicity of the denotational semantics over $\mathcal{N}$, and its congruence with the operational semantics for finitely nondeterministic terms.
- The separating contexts for traces, divergences and failures, including the use of one-to-many renaming.

## Depends on

- [The failures-divergences model of CSP](the-failures-divergences-model.md)
- [The operational semantics of CSP](csp-operational-semantics.md)
- [Traces, failures and divergences of a process](traces-failures-and-divergences-of-a-process.md)

## Proof depends on

- [The failures-divergences model of CSP](the-failures-divergences-model.md)
- [The operational semantics of CSP](csp-operational-semantics.md)
- [Traces, failures and divergences of a process](traces-failures-and-divergences-of-a-process.md)
- [Denotational semantics of CSP](denotational-semantics-of-csp.md)
- [Congruence of the operational and denotational semantics of CSP](congruence-of-operational-and-denotational-csp.md)
- [CSP operators are monotone and continuous over the failures-divergences model](csp-operators-are-monotone-over-failures-divergences.md)

## Sources

- A. W. Roscoe, *The Theory and Practice of Concurrency*, Prentice Hall (1997; revised edition 2005), [https://www.cs.ox.ac.uk/people/bill.roscoe/publications/68b.pdf](https://www.cs.ox.ac.uk/people/bill.roscoe/publications/68b.pdf) (Section 9.3, Theorem 9.3.1(iii): full abstraction of the failures-divergences semantics of finitely nondeterministic CSP with respect to the test $T_3$, for finite $\Sigma$).
- S. D. Brookes and A. W. Roscoe, "An improved failures model for communicating processes", Seminar on Concurrency, Lecture Notes in Computer Science 197, Springer (1985), 281–305, [https://doi.org/10.1007/3-540-15670-4_14](https://doi.org/10.1007/3-540-15670-4_14) (the failures-divergences model with separate divergence component and catastrophic divergence).
- S. D. Brookes, C. A. R. Hoare and A. W. Roscoe, "A theory of communicating sequential processes", Journal of the ACM 31(3) (1984), 560–599, [https://doi.org/10.1145/828.833](https://doi.org/10.1145/828.833) (the original failures model, in which divergence is identified with chaos).
