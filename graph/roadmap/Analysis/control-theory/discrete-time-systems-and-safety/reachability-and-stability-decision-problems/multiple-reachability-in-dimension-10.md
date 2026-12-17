# Multiple reachability for linear dynamical systems is undecidable in dimension 10

No algorithm decides, given semialgebraic source and target sets in ℝ¹⁰ and a rational 10 × 10 matrix, whether some source point has an orbit meeting the target in at least 9 distinct points; for multiplicity 1 it is the Reachability Problem, which includes Skolem's Problem (point-to-hyperplane reachability), whose decidability is open.

**Setting.** For $M \in \mathbb Q^{d \times d}$ and $p \in \mathbb R^d$ (a row vector) the orbit is $O_M(p) = \{p M^n : n \in \mathbb N\}$. A semialgebraic set is given by a Boolean combination of polynomial inequalities with rational coefficients. The *Multiple Reachability Problem* asks, given semialgebraic $S, T \subseteq \mathbb R^d$, a matrix $M \in \mathbb Q^{d \times d}$ and a positive integer $m$, whether there is $p \in S$ with $|O_M(p) \cap T| \ge m$.

**Theorem (Karimov, Kelmendi, Ouaknine and Worrell).** The Multiple Reachability Problem is undecidable, already in dimension $d = 10$ with fixed multiplicity $m = 9$, with a semialgebraic source set and a hyperplane as target. With an algebraic source set and a hyperplane target it is undecidable in dimension $19$ with $m = 9$.

In the reduction the matrix is not diagonalizable. The same paper proves that in dimension $2$ multiple reachability is decidable when $M$ is a rotation and, for any $M$, when the target is a half-plane.

## Depends on

- [Semialgebraic set](../../../../Logic/model-theory/wilkie-s-conjecture/is-semialgebraic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../TheoryOfComputation/undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [Positive integer zeros reduce to distinct positive integer zeros by partitioning variables](positive-zero-partition-reduction.md)
- [Distinct positive Diophantine coordinates correspond to hyperplane hitting times](diophantine-roots-as-hyperplane-hits.md)

## Expansion

For Proposition III.2, combine the variable-partition equivalence with undecidability of Hilbert's tenth problem over the positive integers, using the Davis–Putnam–Robinson–Matiyasevich theorem and undecidability of halting. The fixed-arity argument in Proposition III.3 also requires Jones's theorem that Hilbert's tenth problem over the positive integers is undecidable with nine unknowns. A partition may leave fewer than nine variables; the fixed-arity reduction must pad those polynomials with unused variables, assigning fresh positive integers to the new coordinates to preserve pairwise distinctness.

The algebraic-source lemma counts distinct positive hitting times. To obtain a decision reduction for multiplicity $n$ in dimension $2n+1$, justify that the hits counted by the construction occur at distinct orbit points. For dimension $n+1$, use effective real quantifier elimination to project away the last $n$ coordinates of the source and justify that this projection preserves the target-hit count for positive times. These steps yield the reductions from distinct positive integer solvability in $n$ variables; taking $n=9$ gives the two dimensions in Theorem III.6.

## Sources

- Toghrul Karimov, Edon Kelmendi, Joël Ouaknine and James Worrell, "Multiple reachability in linear dynamical systems", in *2025 40th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS)*, IEEE, 2025, pp. 651–663, <https://doi.org/10.1109/LICS65433.2025.00055>; read as arXiv:2403.06515v2, <https://arxiv.org/abs/2403.06515v2>: the problem in Section I, Theorem I.1 and Theorem I.2, and Problem III.1, Proposition III.2, Proposition III.3 and Theorem III.6 of Section III, of that version.
