# Convergence of operation-based CRDTs

An operation-based replicated object with a common initial state, exactly-once eventual delivery to every replica, causal delivery, terminating methods, and satisfied delivery preconditions satisfies strong eventual consistency if concurrent updates commute on reachable states where both are enabled and preserve each other's enabledness.

Growing finite event prefixes represent the history. An issue's position identifies its update occurrence; issuing applies it locally, and receipts naming non-issues carry no update. Replica states are folds of their chronological update lists, whose sets are the history's delivered sets. Effectors are total extensions of their enabled behavior. Both effectors and enabledness respect the chosen state equivalence, so equivalent states support the same subsequent updates. Commutation is required only after a [valid update prefix](valid-update-prefix.md) excluding the two pending occurrences, where both preconditions hold. These prefixes range over all causally valid enabled reorderings, including intermediate prefixes, rather than just the observed replica lists. Commutation also preserves both preconditions. After any valid update prefix, an unapplied issued occurrence is enabled if all its causal predecessors are present.

Strong convergence compares correct replicas at independently chosen observation ticks: equal delivered-update sets imply equivalent states immediately. Termination concerns every started method.

Trace formulation after Shapiro, Preguiça, Baquero and Zawirski, *Conflict-free Replicated Data Types*, SSS 2011, §2.4, Theorem 2 (RR-7687 v2, Theorem 2.2). This formulation assumes eventual delivery even to replicas not designated correct; the source's liveness argument requires delivery to correct recipients.

## Sources

- M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski, "Conflict-free replicated data types", *SSS 2011*, LNCS 6976, Springer, 2011; INRIA research report RR-7687, Theorem 2.2
