# Safety failure labels on a counterstrategy graph

Let $G_c$ be a finite counterstrategy graph with projection $\theta$ to game valuations. Consider the safety case in which the failures being marked are missing legal system responses to the selected environment input. A **failure-imminent** vertex is a vertex of $G_c$ with no outgoing edge.

For an automatic controller whose states are game valuations, the safety label $F(q)$ is true exactly when some failure-imminent vertex $v$ has $\theta(v)=q$. This test is existential over the counterstrategy memory.

Form the condensation $D$ by contracting each strongly connected component, keeping edges between distinct components. Mark a component initial if it contains an initial vertex and failure-prone if it contains a failure-imminent vertex. These are labels on components, not on projected game valuations. The safety convention here does not include the paper's separate marks for fairness violations.

## Depends on

- [Finite-memory counterstrategy graph](finite-memory-counterstrategy-graph.md)
- [Human-in-the-loop controller model](../human-in-the-loop-controller-model.md)
- [Strongly connected vertices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/strongly-connected.md)
- [Acyclic condensation](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/condensation-acyclic.md)

## Sources

- W. Li, D. Sadigh, S. S. Sastry and S. A. Seshia, [*Synthesis for Human-in-the-Loop Control Systems*](https://sites.bu.edu/depend/files/2017/02/hilp-tacas14.pdf#page=9), TACAS 2014, §5.1, pp. 9–10, safety violation, controller labelling and contraction (authors' pagination).
