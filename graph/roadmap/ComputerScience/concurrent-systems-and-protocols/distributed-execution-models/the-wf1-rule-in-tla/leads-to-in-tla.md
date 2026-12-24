# Leads-to in TLA

For temporal formulas $F$ and $G$, the leads-to formula is defined by

$$
(F\leadsto G) = \Box(F\Rightarrow\Diamond G).
$$

On a behavior, each index $i$ satisfying $F$ must have an index $j\ge i$ satisfying $G$. The same index may serve for both.

## Depends on

- [Temporal formulas on TLA behaviors](temporal-formulas-on-tla-behaviors.md)

## Proof depends on

None.

## Sources

- L. Lamport, [*The Temporal Logic of Actions*](https://lamport.azurewebsites.net/pubs/lamport-actions.pdf), author's copy accepted by ACM TOPLAS in December 1993, §3.2.3 and §5.6, Figure 4.
- L. Lamport, [*Specifying Systems*](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf), Addison-Wesley, first printing, 2002, §8.1, p. 91, for the suffix interpretation.
