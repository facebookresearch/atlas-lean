# Actions in TLA

In the temporal logic of actions (TLA), a state assigns a value to each name in an infinite set of flexible variables. Write $\mathrm{St}$ for all such assignments. Truth values are separate from the data values assigned to variables.

An action $A$ is a Boolean expression built from constants, variables and primed variables. It describes a relation on pairs of states $(s,t)$. In $A(s,t)$, an unprimed flexible variable takes its value from $s$ and a primed one from $t$. Rigid variables act as parameters fixed across states. Quantifiers in actions bind only rigid variables.

A state predicate $P$ is a Boolean test on one state, expressed without primed variables after expanding abbreviations. As an action it tests $P(s)$, while $P'$ tests $P(t)$. A state function $v$ is a non-Boolean expression in constants and unprimed variables. On the pair $(s,t)$, the expressions $v$ and $v'$ denote $v(s)$ and $v(t)$ respectively.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. Lamport, [*The Temporal Logic of Actions*](https://lamport.azurewebsites.net/pubs/lamport-actions.pdf), author's copy accepted by ACM TOPLAS in December 1993, §§2.1–2.4 and 2.6–2.7, equations (1)–(3), and §5.6, Figure 4.
