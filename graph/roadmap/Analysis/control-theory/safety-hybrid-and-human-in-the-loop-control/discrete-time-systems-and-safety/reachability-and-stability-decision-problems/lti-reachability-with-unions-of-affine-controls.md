# Reachability in LTI systems with finite unions of affine control subspaces is undecidable

Reachability between two states of a discrete-time linear time-invariant control system is undecidable when the set of controls may be a finite union of affine subspaces, although it is decidable in polynomial time when the set of controls is a single affine subspace.

**Theorem (Fijalkow, Ouaknine, Pouly, Sousa-Pinto and Worrell).** The [LTI Reachability Problem](discrete-time-lti-control-systems.md) is undecidable for LTI systems whose sets of controls are finite unions of affine subspaces: no algorithm decides, given $d$, a rational matrix $A \in \mathbb Q^{d \times d}$, a set of controls $U \subseteq \mathbb R^d$ given as a finite union of affine subspaces (by rational data), and states $s, t \in \mathbb Q^d$, whether $s$ can reach $t$ in the system $x_{k+1} = A x_k + u_k$, $u_k \in U$.

The dimension $d$ and the number of affine subspaces are part of the input. For a single affine subspace (in particular a linear subspace) the problem is decidable in polynomial time (Kannan and Lipton).

## Depends on

- [Discrete-time linear time-invariant control systems and their reachability problem](discrete-time-lti-control-systems.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Integer lists are successive differences of nonnegative times](integer-differences-of-nonnegative-times.md)
- [Block diagonal matrices combine powering constraints with shared exponents](block-diagonal-powering-conjunction.md)
- [Stacking columns reduces matrix powering to fixed-order vector reachability](matrix-powering-to-vector-reachability.md)

## Expansion

The Appendix A hardness chain requires the full reduction from Hilbert's tenth problem to generalized matrix powering (Theorem A.1), including the arithmetic encodings, the alignment of shared exponent positions, and the restriction to nonzero exponents. The block-diagonal identity handles conjunction once those positions are aligned. The column-stacking equivalence gives the reduction used in Theorem A.3, whose undecidability conclusion relies on Theorem A.1. The passage from the appendix's nonzero exponents and nonzero vectors to the Section 2.1 problem, which permits arbitrary integer exponents, also requires justification.

The LTI reduction uses $(k+1)d+k$ coordinates and transition matrix $\operatorname{diag}(I_d,A_1,\ldots,A_k,I_k)$. Its proposed transfers move a vector between adjacent $d$-dimensional blocks and increment the corresponding one of the last $k$ counters. To derive the claimed reachability equivalence from $s=(x,0,\ldots,0)$ to $t=(0,\ldots,0,y,1,\ldots,1)$, the construction needs a finite union of rational affine subspaces that permits optional and simultaneous transfers, with the terminal counters forcing exactly one transfer of each type. As printed, $V_1+\cdots+V_k$ increments every counter at every step. Claim 2.3 also requires a horizon containing every scheduled transfer: Claim 2.2 realizes arbitrary integer differences $t_{i+1}-t_i$ but does not guarantee that $t_{k+1}$ is at least every transfer time. Both directions of the reachability equivalence must account for this terminal constraint and match the ordered product to the block recurrence, which applies each $A_i^{t_{i+1}-t_i}$ to the vector from the preceding block.

The separate boundary results are Skolem hardness for controls $V\cup\{0\}$ with $V$ a rational affine subspace (Theorem 2.6), Positivity hardness for rational compact convex polytopic controls via Markov reachability (Theorem 2.4), and decidability from the origin to a bounded convex polytopic target when the bounded convex polytopic control set contains the origin in its relative interior, the spectral radius of $A$ is less than one, and some positive power of $A$ has only real eigenvalues (Section 3, Theorem 3.10).

## Sources

- Nathanaël Fijalkow, Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, "On the decidability of reachability in linear time-invariant systems", in *Proceedings of the 22nd ACM International Conference on Hybrid Systems: Computation and Control (HSCC 2019)*, ACM, 2019, pp. 77–86, <https://doi.org/10.1145/3302504.3311796>; read as arXiv:1802.06575v2, <https://arxiv.org/abs/1802.06575v2>: Theorem 2.1 in Section 2.1 ("Undecidability") of that version, its proof with Claims 2.2 and 2.3, and Appendix A ("Undecidability for invertible matrix problems": Theorem A.1 on generalized matrix powering and Theorem A.3 on vector reachability); the polynomial-time case for linear control sets is recalled in Section 1 of that version, after R. Kannan and R. J. Lipton.
