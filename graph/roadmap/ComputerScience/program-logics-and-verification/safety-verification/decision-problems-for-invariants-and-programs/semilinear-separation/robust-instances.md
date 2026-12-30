# Semilinear separation on robust instances is undecidable

The dimension $d$ and the number $k$ of matrices are part of the input. An instance consists of matrices $A_1,\ldots,A_k\in\mathbb{A}^{d\times d}$ and points $x,y\in\mathbb{A}^d$, where $\mathbb{A}\subseteq\mathbb{C}$ is the field of algebraic numbers. Each entry is specified by a minimal polynomial and an approximation distinguishing its root. Let $R$ be the set of points reachable from $x$ by finitely many applications of the matrices, including $x$ itself. The instance is **robust** if $y\notin\overline{R}$, where the bar denotes topological closure.

Even with this promise, no algorithm decides whether some semilinear set $I\subseteq\mathbb{C}^d$ satisfies

$$
x\in I, \qquad A_i I\subseteq I\quad(1\le i\le k), \qquad y\notin I.
$$

Here semilinearity is defined by finite Boolean combinations of linear inequalities with real algebraic coefficients in the real and imaginary parts. Closedness of $I$ is not required.

## Depends on

- [Instance of the semilinear invariant problem](../invariants-of-loops/instance.md)
- [Reachable points](../invariants-of-loops/reachable.md)
- [Robustness](../invariants-of-loops/is-robust.md)
- [Semilinearity in complex space](../invariants-of-loops/is-complex-semilinear.md)
- [Existence of a separating invariant](../invariants-of-loops/has-separating-invariant.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of infinite Post correspondence with nine pairs](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/the-infinite-post-correspondence-problem-is-unde.md)
- [König's lemma for finitely branching graphs](../../../../concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)
- [Nine word matrices for infinite Post correspondence](word-matrices.md)

## Expansion

Appendix A (p. 21) sets the following goal for the reduction: the constructed instance should admit a separating invariant if and only if the $\omega$-PCP instance has **no** infinite match. The input in §4.1 (pp. 10–11) consists of nine pairs of nonempty words over $\{0,2\}$. Account for this restriction when using the nine-pair theorem. In the no-match case, isolate the uniform bound on the first mismatch obtained with König's lemma.

Section 4.3 (pp. 13–15) uses guards to explain the counter argument. For the unguarded problem use Appendix A (pp. 19–22): the nine word updates and seven auxiliary matrices act on three blocks of seven coordinates. Separate the robustness check from the two directions of the reduction:

- With no infinite match, verify that the proposed semilinear invariant contains the initial point, excludes the target and is stable under every update.
- With a match, write $y_t=(0_{14},-1,0,0,t,0,0,1)$, where $0_{14}$ is a block of fourteen zeros. Establish reachability of $y_{2n}$ for every integer $n\ge 0$. The last paragraph of Appendix A uses semilinearity to get an odd positive index in the invariant, then the decrement by two to force the target $y_1$.

## Sources

- N. Fijalkow, E. Lefaucheux, P. Ohlmann, J. Ouaknine, A. Pouly and J. Worrell, *On the Monniaux Problem in Abstract Interpretation*, SAS 2019, LNCS 11822, [arXiv:1907.08257v1](https://arxiv.org/abs/1907.08257v1), §§2–3.1 (pp. 5–7), Theorem 10 and the paragraph following it (p. 7), §4.1 (pp. 10–12), §4.3 (pp. 13–15) and Appendix A (pp. 19–22).
