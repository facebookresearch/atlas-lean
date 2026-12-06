# Correctness of the milestone and case goal-refinement patterns

Goal refinement patterns let an analyst refine a goal into subgoals by matching a library entry whose correctness was proved once, instead of proving each refinement. The two most used patterns refine an Achieve goal $P \Rightarrow \Diamond Q$; correctness means that the subgoals entail the parent.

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

**Proof.** Fix a history and a position $i$ where $P$ holds; all subgoals hold at every position because of the $\Box$.

1. By the first subgoal $R$ holds at some $j \ge i$; by the second, $Q$ holds at some $k \ge j \ge i$.
2. By the second subgoal $R$ holds at some $j \ge i$. By the third, $P \,\mathcal{W}\, Q$ holds at $i$. If $Q$ holds at some $k$ with $i \le k \le j$, we are done. Otherwise, in both cases of the unless operator $P$ holds at every position from $i$ through $j$ (in the second case the first $Q$ after $i$ comes after $j$); so $P \wedge R$ holds at $j$ and the first subgoal gives $Q$ at some $m \ge j \ge i$. $\square$

**No subgoal can be dropped.** For the milestone pattern, the history with $P, R$ true and $Q$ false everywhere satisfies $P \Rightarrow \Diamond R$ but not the parent; the history with $P$ true, $R, Q$ false satisfies $R \Rightarrow \Diamond Q$ but not the parent. For the case pattern, take the history where $P$ holds only at position $0$, $R$ only at position $1$ and $Q$ never: $P \wedge R$ never holds, $P \Rightarrow \Diamond R$ holds, and the parent fails at $0$, so the unless subgoal is necessary; the history with $P$ always true, $R$ always true and $Q$ never satisfies the second and third subgoals but not the parent; the history with $P$ always true and $R$, $Q$ never satisfies the first and third subgoals but not the parent.

**Remark.** The milestone pattern also holds when $\Diamond$ is read strictly ($j > i$); the proof is unchanged.

## Depends on

- [Goal satisfaction and goal divergence](goal-satisfaction-and-divergence.md)
- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [Semantics of eventually](../../../../Logic/temporal-logic/linear-temporal-logic/eventually-iff.md)

## Proof depends on

- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [Semantics of eventually](../../../../Logic/temporal-logic/linear-temporal-logic/eventually-iff.md)
- [Goal satisfaction and goal divergence](goal-satisfaction-and-divergence.md)

## Sources

- Axel van Lamsweerde, "Goal-Oriented Requirements Engineering: A Guided Tour", in *Proceedings of the 5th IEEE International Symposium on Requirements Engineering (RE'01)*, Toronto, August 2001, pp. 249–263, [source text](https://doi.org/10.1109/ISRE.2001.948567): Section 5.1, "Goal verification", p. 253: the decomposition-by-milestone pattern refining $P \Rightarrow \Diamond Q$ into $P \Rightarrow \Diamond R$, $R \Rightarrow \Diamond Q$, and the decomposition-by-case pattern into $P \wedge R \Rightarrow \Diamond Q$, $P \Rightarrow \Diamond R$, $P \Rightarrow P \,\mathcal{W}\, Q$, with the statement that such patterns are proved correct and complete once for all. The proofs and the necessity examples are written out here.
