# Datalog nonemptiness over a fixed structure

Fix a relational structure $\mathcal A$. An instance of the **Datalog nonemptiness problem over $\mathcal A$** consists of a Datalog program $\Pi$ over $\mathcal A$ and an intensional symbol $P$ of $\Pi$. The answer is yes exactly when

$$
P_\infty^{\Pi,\mathcal A}\ne\varnothing,
$$

where $P_\infty^{\Pi,\mathcal A}$ is the union of the stage interpretations of $P$. For a nullary $P$, nonemptiness means that the empty tuple belongs to this relation. No tuple is supplied as input, and no representation or decidability assumption on the fixed structure is required.

## Depends on

- [Stage semantics for Datalog over a relational structure](stage-semantics.md)

## Proof depends on

None (definition).

## Sources

- Martin Grohe and Goetz Schwandtner, [“The Complexity of Datalog on Linear Orders”](https://arxiv.org/pdf/0902.1179v2), *Logical Methods in Computer Science* 5(1:4), 2009, §2.1, pp. 2–3 (footnote 2 and the result relation), and §2.3, p. 4 (the nonemptiness problem and its distinction from the tuple problem).
