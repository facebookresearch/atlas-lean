# The leads-to property on symmetric rings

Let a symmetric unidirectional ring protocol have value set $D$. Two relations $r,q\subseteq D^2$ specify conjunctive predicates on the states of each ring of size $N>1$:

$$
R_N(x) \iff \forall i\in\mathbb Z/N\mathbb Z,\ (x_{i-1},x_i)\in r,
\qquad
Q_N(x) \iff \forall i\in\mathbb Z/N\mathbb Z,\ (x_{i-1},x_i)\in q.
$$

For liveness, this page takes computations to be maximal sequences of states connected by protocol steps. Such a sequence is infinite or ends at a deadlock, possibly its initial state. There is no fairness condition.

The protocol satisfies $R\leadsto Q$ exactly when, for every finite $N>1$ and every such computation starting at a state $s_0$ with $R_N(s_0)$, some state $s_j$ of the computation satisfies $Q_N(s_j)$. The index $j$ may be zero. The computation need not stay in $Q_N$ after that visit.

## Depends on

- [Symmetric unidirectional ring protocols](symmetric-uni-ring-protocol.md)

## Proof depends on

None.

## Sources

- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://theory.stanford.edu/~barrett/fmcad/fmcad2019_proceedings.pdf#page=95), FMCAD 2019, pp. 78–86, §I, p. 78 (no fairness or closure requirement), Definition II.3 and the discussion of livelock and deadlock, pp. 79–80 (predicates and satisfaction). Maximality is the convention used here for complete runs.
- Ali Ebnenasir, [*Verification and Synthesis of Symmetric Uni-Rings for Leads-To Properties*](https://arxiv.org/pdf/1905.09726v1), arXiv:1905.09726v1 (2019), Definition 2.3, p. 4 and proof of Theorem 3.2, p. 7 (initial-state test and deadlock or livelock obstruction).
