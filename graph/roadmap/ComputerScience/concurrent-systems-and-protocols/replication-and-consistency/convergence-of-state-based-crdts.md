# Convergence of state-based CRDTs

Let $(S, s^0, q, u, m)$ be a [monotonic semilattice object](monotonic-semilattice-objects.md): $S$ is a join-semilattice, the merge is $m(s, s') = s \sqcup s'$, every update method is inflationary, and the state after a query gives the same query results as the state before it. Consider a [history](history.md) of it, with update occurrence identifiers, and suppose that each occurrence $e$ comes with an origin replica and tick, an update method $\mu(e)$ with its arguments, and a recorded pre-state $\pi(e)$. Assume:

- every replica starts at the initial state $s^0$;
- each step of each replica $r$ at tick $t$ is one of the following:
  - a no-op: the payload is unchanged and nothing is delivered;
  - a local update: a single occurrence $e$ with origin $(r, t)$, delivered to no replica before snapshot $t$, is delivered; its pre-state $\pi(e)$ is the current payload, and the new payload is $u_{\mu(e)}$ applied to it;
  - a merge with the payload of some replica $j$ at an earlier snapshot $t' < t$: the new payload is the merge of the current payload with it, and the step delivers exactly the occurrences [delivered](delivered.md) to $j$ before snapshot $t'$;
- the history has [eventual delivery](eventual-delivery.md) and [termination](termination.md).

Then:

1. the payload of each replica $r$ at each snapshot $t$ is the least upper bound of $s^0$ and the payloads $u_{\mu(e)}(\pi(e))$ for the occurrences $e$ delivered to $r$ before $t$;
2. any two snapshots with the same delivered set, at the same or different replicas and ticks, have equal payloads;
3. the history is [strongly eventually consistent](strong-eventual-consistency.md), with payload equality as the equivalence of states.

The payload changes only through updates and merges. A query execution can be represented by a no-op step only if it leaves the payload unchanged; the query law of the object alone does not ensure this. Neither a least initial state, nor monotone update functions, nor finitely many replicas are needed.

## Sources

- M. Shapiro, N. Preguiça, C. Baquero and M. Zawirski, "Conflict-free replicated data types", *SSS 2011*, LNCS 6976, Springer, 2011; INRIA research report RR-7687, Theorem 2.1, with the convention above that a query execution is represented by a no-op step only if it leaves the payload unchanged.
