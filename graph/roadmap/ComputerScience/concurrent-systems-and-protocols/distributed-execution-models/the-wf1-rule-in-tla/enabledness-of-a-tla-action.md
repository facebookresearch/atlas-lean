# Enabledness of a TLA action

For an action $A$, the state predicate $\mathrm{ENABLED}\,A$ tests whether $A$ has any possible target from the current state $s$:

$$
(\mathrm{ENABLED}\,A)(s) \iff \exists t\in\mathrm{St},\ A(s,t).
$$

The target $t$ ranges over the entire state space $\mathrm{St}$.

## Depends on

- [Actions in TLA](actions-in-tla.md)

## Proof depends on

None.

## Related topics

- [Action Class Enabled](../action-class-enabled.md)

## Sources

- L. Lamport, [*The Temporal Logic of Actions*](https://lamport.azurewebsites.net/pubs/lamport-actions.pdf), author's copy accepted by ACM TOPLAS in December 1993, §2.7, equation (5).
