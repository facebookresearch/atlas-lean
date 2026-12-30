# Projection of a slot-stable slot-outcome

In the [agent–slot market](the-agent-slot-market-and-slot-stability.md), the set $X$ of contracts may be arbitrary. Let $\tilde Y$ be a finite slot-outcome. Its *projection* forgets the slots and keeps each underlying contract just once:

$$\varpi(\tilde Y) = \{x : \langle x; s \rangle \in \tilde Y \text{ for some } s\}.$$

Suppose equality of agents, branches and contracts is decidable. If $\tilde Y$ is slot-stable, then $\varpi(\tilde Y)$ is an [outcome](matching-with-slot-specific-priorities.md): it contains at most one contract for each agent and at most $q_b$ contracts for each branch $b$ with $q_b$ slots.

See also [stability of the projection](slot-stable-slot-outcomes-project-to-stable-outcomes.md) in the finite-contract model.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, ["Matching with slot-specific priorities: Theory"](https://www.econometricsociety.org/publications/theoretical-economics/2016/05/18/Matching-with-slot-specific-priorities-theory/file/1839-15470-1-PB.pdf), Theoretical Economics 11 (2016), 683–710, Section 2.1 (p. 687) and Section 3.1, projection and Lemma 2 (p. 691).
