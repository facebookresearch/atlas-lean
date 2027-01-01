# Datalog nonemptiness over a fixed structure

**Definition.** Fix a relational structure $\mathcal A$ with universe $A$ and a finite relational vocabulary. An instance consists of a finite Datalog program $\Pi$ over $\mathcal A$ and a designated intensional predicate symbol $P$ of $\Pi$. The intensional symbols are those that occur in rule heads; the other symbols occurring in the program are extensional. The vocabulary of $\mathcal A$ must contain every extensional symbol of $\Pi$ and no intensional symbol of $\Pi$.

The rules use relational atoms on variables, allow nullary predicates and repeated variables, and do not require head variables to occur in the body. Starting with all intensional relations empty and holding the extensional relations fixed, let $P_\infty^{\Pi,\mathcal A}\subseteq A^k$ be the interpretation of $P$ in the least fixed point, where $k$ is the arity of $P$. The *Datalog nonemptiness problem over* $\mathcal A$ is to decide whether $P_\infty^{\Pi,\mathcal A}\ne\varnothing$. For $k=0$, the only possible tuple is the empty tuple $()$, so nonemptiness means that $()$ is derived. The paper asks the complementary question $P_\infty^{\Pi,\mathcal A}=\varnothing$ under the same name.

Neither $\mathcal A$ nor a tuple of its elements is part of the input. The definition requires no effective presentation of $\mathcal A$, unlike the tuple-membership problem studied in the paper.

## Depends on

- [Datalog programs and the immediate consequence operator](../datalog-programs-and-the-immediate-consequence-operator.md)

## Sources

- Martin Grohe and Goetz Schwandtner, “The Complexity of Datalog on Linear Orders,” *Logical Methods in Computer Science* 5(1), Paper 4 (2009), <https://arxiv.org/pdf/0902.1179v2>, Section 2.1 (pp. 2–3) for rules, nullary relations, and fixed-point evaluation; Section 2.3 (p. 4) for the decision problem and the distinction from tuple membership.
