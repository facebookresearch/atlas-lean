# Correctness of the milestone and case goal-refinement patterns

Goal refinement patterns let an analyst refine a goal into subgoals by matching a library entry whose correctness was proved once, instead of proving each refinement. Two common patterns refine an Achieve goal $P \Rightarrow \Diamond Q$; correctness means that the subgoals entail the parent.

**Conventions.** $P$, $Q$, $R$ are LTL formulas, evaluated at positions of infinite histories; $\Diamond \varphi$ holds at position $i$ when $\varphi$ holds at some $j \ge i$; $A \Rightarrow B$ abbreviates $\Box(A \to B)$; $P \,\mathcal{W}\, Q$ ("$P$ unless $Q$") holds at $i$ when either $P$ holds at every $j \ge i$, or there is $k \ge i$ with $Q$ at $k$ and $P$ at every $j$ with $i \le j < k$.

**Theorem.**

1. (Milestone)

    $$
    \{P \Rightarrow \Diamond R,\; R \Rightarrow \Diamond Q\} \models P \Rightarrow \Diamond Q.
    $$

2. (Case)

    $$
    \{P \wedge R \Rightarrow \Diamond Q,\; P \Rightarrow \Diamond R,\; P \Rightarrow P \,\mathcal{W}\, Q\} \models P \Rightarrow \Diamond Q.
    $$

## Depends on

- [Goal satisfaction and goal divergence](goal-satisfaction-and-divergence.md)
- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [Semantics of eventually](../../../../Logic/temporal-logic/linear-temporal-logic/eventually-iff.md)

## Proof depends on

- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [Semantics of eventually](../../../../Logic/temporal-logic/linear-temporal-logic/eventually-iff.md)
- [Goal satisfaction and goal divergence](goal-satisfaction-and-divergence.md)

## Sources

- Axel van Lamsweerde, "Goal-Oriented Requirements Engineering: A Guided Tour", in *Proceedings of the 5th IEEE International Symposium on Requirements Engineering (RE'01)*, Toronto, August 2001, pp. 249–263, [source text](https://doi.org/10.1109/ISRE.2001.948567): Section 5.1, "Goal verification", p. 253: the decomposition-by-milestone pattern refining $P \Rightarrow \Diamond Q$ into $P \Rightarrow \Diamond R$, $R \Rightarrow \Diamond Q$, and the decomposition-by-case pattern into $P \wedge R \Rightarrow \Diamond Q$, $P \Rightarrow \Diamond R$, $P \Rightarrow P \,\mathcal{W}\, Q$. There a pattern is verified a single time, for correctness and completeness, and later decompositions reuse it without a new proof.
