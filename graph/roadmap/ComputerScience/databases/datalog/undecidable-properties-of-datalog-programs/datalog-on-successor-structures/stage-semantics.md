# Stage semantics for Datalog over a relational structure

Let $\Pi$ be a Datalog program over $\mathcal A$ with universe $A$. For each intensional relation symbol $R$, start with $R_0^{\Pi,\mathcal A}=\varnothing$. The extensional relations keep their interpretations in $\mathcal A$. Cycle through the rules in a fixed order, applying one rule at each stage.

Suppose the rule at stage $i\geq 1$ has head $P(\bar x)$. Take every assignment of its variables to $A$ for which all body atoms hold, using the intensional relations from stage $i-1$ and the fixed extensional relations. Form $P_i^{\Pi,\mathcal A}$ by adding the resulting head tuples to $P_{i-1}^{\Pi,\mathcal A}$. Leave all other intensional relations unchanged.

The result for $R$ is the union

$$
R_\infty^{\Pi,\mathcal A}=\bigcup_{i\geq 0}R_i^{\Pi,\mathcal A},
$$

whether or not all relations stabilize after finitely many stages.

## Depends on

- [Datalog programs over a relational structure](programs-over-a-relational-structure.md)

## Proof depends on

None (definition).

## Sources

- Martin Grohe and Goetz Schwandtner, [“The Complexity of Datalog on Linear Orders”](https://arxiv.org/pdf/0902.1179v2), *Logical Methods in Computer Science* 5(1:4), 2009, §2.1, p. 3 (rule instantiation, cyclic evaluation and the union of the stages).
