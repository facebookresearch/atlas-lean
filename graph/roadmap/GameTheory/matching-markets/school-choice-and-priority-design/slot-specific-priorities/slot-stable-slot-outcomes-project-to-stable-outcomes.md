# Slot-stable slot-outcomes project to stable outcomes

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), if a slot-outcome $\tilde Y$ is [slot-stable](the-agent-slot-market-and-slot-stability.md), then $\varpi(\tilde Y)$ is a stable outcome. Moreover, for each branch $b$, the computation of $C_b(\varpi(\tilde Y))$ assigns to every slot of $b$ its contract in $\tilde Y$, or its null contract if $\tilde Y$ has none there.

## Depends on

- [Matching with slot-specific priorities](matching-with-slot-specific-priorities.md)
- [The agent–slot market and slot-stability](the-agent-slot-market-and-slot-stability.md)

## Proof depends on

None beyond the statement prerequisites.

Let $Y = \varpi(\tilde Y)$, and for a slot $s$ let $\tilde y_s$ be the contract of $\tilde Y_s$, or $\emptyset_s$.

*Agents.* Each agent's contract in $Y$ comes from a slot-contract it ranks above its null contract, so the contract is acceptable and $C_i(Y) = Y_i$.

*The computation of $C_b(Y)$ follows $\tilde Y$.* Suppose not, and let $s$ be the first slot of $b$ where the computation assigns some $c \ne \tilde y_s$.

- The earlier slots took the contracts $\tilde y$ of $\tilde Y$. These name agents other than those of $\tilde y_s$, since $\tilde Y$ has one slot-contract per agent. So $\tilde y_s$, if real, is available at $s$. As $s$ ranks it above $\emptyset_s$, the contract $c$ is real and ranks strictly above $\tilde y_s$ at $s$.
- Now $c \in Y$, so $\langle c; s' \rangle \in \tilde Y$ for some slot $s' \ne s$ of $b$. As $c$ is available at $s$, its agent was not used by an earlier slot, so $s \triangleleft_b s'$.
- Then agent $i(c)$ ranks $\langle c; s \rangle$ above $\langle c; s' \rangle$, and $s$ ranks it above $\tilde y_s$. So $\langle c; s \rangle$ is a slot-block, a contradiction.
- Hence $C_b(Y) = Y_b$, and $Y$ is individually rational.

*No block.* Suppose a branch $b$ and a set $Z \ne C_b(Y)$ have $Z = C_b(Y \cup Z)$ and $Z_i = C_i(Y \cup Z)$ for every agent of $Z$.

- Each $z \in Z \setminus Y$ is chosen by its agent from $Y \cup Z$, so it is acceptable and strictly better than $Y_{i(z)}$. Hence agent $i(z)$ ranks $\langle z; s \rangle$ above $\tilde Y_{i(z)}$ for every slot $s$ of $b$.
- As there is no slot-block, every slot $s$ of $b$ ranks $\tilde y_s$ strictly above every $z \in Z \setminus Y$.
- Run the computation of $C_b(Y \cup Z)$. By induction each slot takes $\tilde y_s$. Among the available contracts of $Y$ it is the best, by the computation of $C_b(Y)$ with the same removed agents, and it beats every contract of $Z \setminus Y$.
- So $C_b(Y \cup Z) = Y_b = C_b(Y)$, and $Z = C_b(Y)$, a contradiction.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 3.1, Lemma 2, and Appendix, the proof of Lemma 2 (Claims 3 and 4). <https://doi.org/10.3982/TE1839>
