# Subscripted actions in TLA

For an action $A$ and a state function $v$, the two subscripted actions are

$$
[A]_v = A \lor (v'=v), \qquad
\langle A\rangle_v = A \land (v'\ne v).
$$

The square brackets allow any step that preserves $v$, whether or not it satisfies $A$. The angle brackets select only those $A$ steps that change $v$.

## Depends on

- [Actions in TLA](actions-in-tla.md)

## Proof depends on

None.

## Sources

- L. Lamport, [*The Temporal Logic of Actions*](https://lamport.azurewebsites.net/pubs/lamport-actions.pdf), author's copy accepted by ACM TOPLAS in December 1993, §§5.1–5.2, equations (11) and (15).
