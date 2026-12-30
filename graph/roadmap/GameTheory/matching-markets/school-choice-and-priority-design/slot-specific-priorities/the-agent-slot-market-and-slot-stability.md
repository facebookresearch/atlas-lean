# The agent–slot market and slot-stability

The [model of matching with slot-specific priorities](matching-with-slot-specific-priorities.md) assumes a finite set $X$ of contracts. Here $X$ may be arbitrary, but slot-outcomes must be finite. Each contract $x \in X$ names an agent $i(x)$ and a branch $b(x)$. Assume equality of agents and of branches is decidable.

A slot consists of a branch $b$ and one of its $q_b$ positions, numbered in order of precedence $\triangleleft_b$. Write $S_b$ for these slots and $S$ for all slots. A branch with $q_b = 0$ has no slots. The *agent–slot market* pairs each contract with each slot of its branch, giving the slot-contracts

$$\tilde X = \{\langle x; s \rangle : x \in X,\ s \in S_{b(x)}\}.$$

The rankings compare a participant's own slot-contracts and the option of being unmatched:

- A slot $s$ ranks its pairs $\langle x; s \rangle$ and its null contract $\emptyset_s$ according to the strict priority $\Pi^s$ of the underlying contracts and $\emptyset_s$.
- For $i(x) = i(x') = i$, agent $i$ ranks $\langle x; s \rangle$ above $\langle x'; s' \rangle$ exactly when $x \mathrel{P_i} x'$, or when $x = x'$ and $s \triangleleft_{b(x)} s'$. The comparison of $\langle x; s \rangle$ with $\emptyset_i$ is that of $x$ with $\emptyset_i$ under the strict preference $P_i$.

Each agent ranks its null contract above all pairs naming another agent. Each slot ranks its null contract above all pairs naming another slot. There are no other comparisons. Write $\tilde P_i$ and $\tilde\Pi^s$ for these local rankings.

A *slot-outcome* is a finite set $\tilde Y \subseteq \tilde X$. Write $\tilde Y_i$ for the subset naming agent $i$ and $\tilde Y_s$ for the subset naming slot $s \in S$. The slot-outcome is *slot-stable* exactly when:

1. Every $\tilde Y_i$ and every $\tilde Y_s$ has at most one element, and each participant ranks any such element above its own null contract.
2. There is no *slot-block*: no $\langle z; s \rangle \in \tilde X \setminus \tilde Y$ that agent $i(z)$ ranks strictly above its holding and slot $s$ ranks strictly above its holding. The holding is the unique element of the participant's subset when nonempty and the null contract otherwise.

The *projection* $\varpi(\tilde Y)$ forgets the slots: it contains exactly those contracts $x$ for which $\langle x; s \rangle \in \tilde Y$ for some slot $s$. See [feasibility of the projection](projection-of-a-slot-stable-slot-outcome.md) and [agent-optimality among slot-stable slot-outcomes](agent-optimal-slot-stable-slot-outcomes.md).

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 3.1, Definition 5 and the projection (pp. 690–691), and Appendix, proof of Lemma 2, Claims 3–4 (p. 702). <https://doi.org/10.3982/TE1839>
