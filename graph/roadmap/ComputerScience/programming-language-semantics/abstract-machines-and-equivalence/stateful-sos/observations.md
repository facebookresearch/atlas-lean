# Trace and termination equivalence for stateful SOS

Fix a stateful SOS specification over a signature $\Sigma$ and states $S$. Run a closed program $p$ from $s\in S$ by passing each output state to the continuation as its next input. Write $T_p(s)$ for the sequence of **outputs**, starting with the first step, not with the supplied input. It is either a nonempty finite sequence including the output of the stopping step, or an infinite sequence.

Let $E_p(s)$ be the last element of $T_p(s)$ in the finite case and a symbol $\bot\notin S$ otherwise. For programs $p,q$ define

- **trace equivalence** $p\simeq q$ by $T_p(s)=T_q(s)$ for every $s\in S$;
- **termination equivalence** $p\approx q$ by $E_p(s)=E_q(s)$ for every $s\in S$.

In particular, termination equivalence compares final states, not just whether the runs stop. For either observation, its semantics is **compositional** if the corresponding equivalence $R$ is a congruence: for every $n$-ary $f\in\Sigma$ and every two lists of $n$ programs,

$$
(\forall j\in\{1,\ldots,n\},\ p_j\mathrel{R}q_j)
\implies f(p_1,\ldots,p_n)\mathrel{R}f(q_1,\ldots,q_n).
$$

For a constant this just compares the constant with itself.

## Depends on

- [Stateful SOS specifications and their transitions](specifications.md)
- [Equivalence relation](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/equivalence-relation.md)

## Proof depends on

None.

## Sources

- S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat, [*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30), FSCD 2022, LIPIcs 228, article 30, §1, p. 30:1 (compositionality), Example 2.1(1), Definition 4.8 and Remark 4.9 (traces), Definition 4.11 and the preceding map to final states (termination).
