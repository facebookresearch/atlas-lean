# The agent–slot market and slot-stability

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), let $S$ be the set of all slots, and let $\triangleleft_b$ be the precedence order of the slots of $b$. The *agent–slot market* has the slot-contracts

$$\tilde X = \{\langle x; s \rangle : x \in X,\ s \in S_{b(x)}\}.$$

A slot $s$ ranks $\langle x; s \rangle$ above $\langle x'; s \rangle$ exactly when $\Pi^s$ ranks $x$ above $x'$. It ranks its null contract above every slot-contract of another slot and above $\langle x; s \rangle$ whenever $\Pi^s$ ranks $\emptyset_s$ above $x$.

An agent $i$ ranks $\langle x; s \rangle$ above $\langle x'; s' \rangle$ when $x \mathrel{P_i} x'$, or when $x = x'$ and $s \triangleleft_{b(x)} s'$. It ranks its null contract above $\langle x; s \rangle$ when $\emptyset_i \mathrel{P_i} x$ or $i(x) \ne i$. Write $\tilde P_i$ and $\tilde\Pi^s$ for these orders.

A *slot-outcome* is a set $\tilde Y \subseteq \tilde X$. Its *projection* is the set of contracts that occur in it,

$$\varpi(\tilde Y) = \{x : \langle x; s \rangle \in \tilde Y \text{ for some } s\}.$$

Write $\tilde Y_i$ and $\tilde Y_s$ for the slot-contracts of $\tilde Y$ that name agent $i$ or slot $s$.

$\tilde Y$ is *slot-stable* if:

1. every $\tilde Y_i$ and every $\tilde Y_s$ has at most one element, which its agent or slot ranks above its null contract; and
2. there is no *slot-block*: no $\langle z; s \rangle \notin \tilde Y$ that agent $i(z)$ ranks above $\tilde Y_{i(z)}$ and slot $s$ ranks above $\tilde Y_s$, where an empty set stands for the null contract.

The projection of a slot-stable slot-outcome is an outcome. A slot-stable slot-outcome is *agent-optimal* if every agent weakly prefers it, under $\tilde P_i$, to every slot-stable slot-outcome.

## Depends on

- [Matching with slot-specific priorities](matching-with-slot-specific-priorities.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 3.1 and Definition 5. <https://doi.org/10.3982/TE1839>
