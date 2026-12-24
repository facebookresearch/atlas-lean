# Temporal formulas on TLA behaviors

A behavior $\sigma=(s_0,s_1,\ldots)$ is an infinite sequence of states. At index $i\in\mathbb N$, a formula is evaluated on the suffix starting at $s_i$. Satisfaction by $\sigma$ means satisfaction at index zero.

In simple TLA the elementary formulas are state predicates and formulas $\Box[A]_v$ for an action $A$ and a state function $v$. At index $i$, a predicate tests $s_i$, and $\Box[A]_v$ requires $[A]_v(s_j,s_{j+1})$ for every $j\ge i$.

Formulas are built from these by Boolean operations and $\Box$. The Boolean operations apply pointwise. For a temporal formula $F$, the formula $\Box F$ holds at $i$ exactly when $F$ holds at every $j\ge i$, and $\Diamond F$ abbreviates $\neg\Box\neg F$.

The notation $\Diamond\langle A\rangle_v$ abbreviates $\neg\Box[\neg A]_v$: some step $(s_j,s_{j+1})$ with $j\ge i$ satisfies $\langle A\rangle_v$.

## Depends on

- [Actions in TLA](actions-in-tla.md)
- [Subscripted actions in TLA](subscripted-actions-in-tla.md)

## Proof depends on

None.

## Related topics

- [Satisfaction at a position of a run](../../../../Logic/temporal-logic/linear-temporal-logic/satisfies-at-2.md)
- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [The eventually operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/eventually.md)

## Sources

- L. Lamport, [*The Temporal Logic of Actions*](https://lamport.azurewebsites.net/pubs/lamport-actions.pdf), author's copy accepted by ACM TOPLAS in December 1993, §§3.1–3.2.1 and 4.1 for evaluation, §§5.1–5.2 and 5.6 (Figure 4) for simple TLA, and Note 8 for the action abbreviation.
