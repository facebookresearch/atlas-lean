# Soundness of the WF1 rule for leads-to

Let $P,Q$ be state predicates, $N,A$ actions and $v$ a state function in TLA. A common choice for $v$ is the tuple of the specification's variables. The rule WF1 has the following three premises:

$$
\begin{aligned}
P \land [N]_v &\Rightarrow (P' \lor Q'), \\
P \land \langle N \land A\rangle_v &\Rightarrow Q', \\
P &\Rightarrow \mathrm{ENABLED}\,\langle A\rangle_v.
\end{aligned}
$$

Its conclusion is

$$
\Box[N]_v \land \mathrm{WF}_v(A) \Rightarrow (P\leadsto Q).
$$

The rule is sound: if the first two implications hold on all pairs of states and the third holds in all states, the conclusion holds on every infinite behavior. Validity ranges over all assignments to free rigid variables. In particular, on a behavior satisfying the two conditions on the left of the conclusion, every occurrence of $P$ has an occurrence of $Q$ at the same or a later index.

## Depends on

- [Actions in TLA](actions-in-tla.md)
- [Subscripted actions in TLA](subscripted-actions-in-tla.md)
- [Enabledness of a TLA action](enabledness-of-a-tla-action.md)
- [Temporal formulas on TLA behaviors](temporal-formulas-on-tla-behaviors.md)
- [Leads-to in TLA](leads-to-in-tla.md)
- [Weak fairness in TLA](weak-fairness-in-tla.md)

## Proof depends on

None.

## Sources

- L. Lamport, [*The Temporal Logic of Actions*](https://lamport.azurewebsites.net/pubs/lamport-actions.pdf), author's copy accepted by ACM TOPLAS in December 1993, §§2.5–2.6 and 3.3 for validity, §5.6, Figure 5, p. 17, for WF1 and p. 18 for its soundness argument.
- L. Lamport, *The Temporal Logic of Actions*, [ACM Transactions on Programming Languages and Systems 16(3), 1994, pp. 872–923](https://lamport.azurewebsites.net/pubs/pubs.html#lamport-actions), journal printing (not read; unverified).
- L. Lamport, [*Specifying Systems*](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf), Addison-Wesley, first printing, 2002, §8.1, p. 91, for leads-to and §8.4, pp. 96–98, for the usual choice of $v$ and for weak fairness.
