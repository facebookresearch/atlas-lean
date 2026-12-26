# Weak fairness in TLA

For an action $A$ and a state function $v$, weak fairness is the temporal formula

$$
\mathrm{WF}_v(A) =
(\Box\Diamond\langle A\rangle_v) \lor
(\Box\Diamond\neg\mathrm{ENABLED}\,\langle A\rangle_v).
$$

It requires infinitely many $A$ steps that change $v$ if, from some index onward, every state admits such a step. Both the occurrence test and the enabledness test concern $\langle A\rangle_v$, not $A$ alone.

## Depends on

- [Actions in TLA](actions-in-tla.md)
- [Subscripted actions in TLA](subscripted-actions-in-tla.md)
- [Enabledness of a TLA action](enabledness-of-a-tla-action.md)
- [Temporal formulas on TLA behaviors](temporal-formulas-on-tla-behaviors.md)

## Proof depends on

None.

## Related topics

- [Weak and strong fairness](../weak-and-strong-fairness.md)
- [Weakly Fair](../weakly-fair.md)

## Sources

- L. Lamport, [*The Temporal Logic of Actions*](https://lamport.azurewebsites.net/pubs/lamport-actions.pdf), author's copy accepted by ACM TOPLAS in December 1993, §5.3, equation (17), for the definition.
- L. Lamport, [*Specifying Systems*](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf), Addison-Wesley, first printing, 2002, §8.4, pp. 96–98, equations (8.7)–(8.9), for the interpretation in terms of continuous enabledness.
