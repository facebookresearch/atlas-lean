# Complexity of exact semidefinite feasibility

Is the exact feasibility problem for semidefinite programs with rational data in $\mathsf{P}$, in $\mathsf{NP}$, or in $\mathsf{coNP}$ in the Turing model? It holds that the problem is in $\mathsf{NP}$ if and only if it is in $\mathsf{coNP}$, and no polynomial-time algorithm is known.

**Problem (SDFP).** The input is integers $n, m \ge 1$ and symmetric matrices $Q_0, Q_1, \dots, Q_m \in \mathbb{Q}^{n \times n}$ with entries in binary. The answer is yes if and only if there exists $x \in \mathbb{R}^m$ with

$$
Q_0 + \sum_{i=1}^{m} x_iQ_i \succeq 0,
$$

where $\succeq 0$ means positive semidefinite. The feasible $x$ need not be rational, and feasibility is decided exactly, without tolerance.

**Question.** In the Turing model with binary input length $L$, is SDFP in $\mathsf{P}$? Is it in $\mathsf{NP} \cap \mathsf{coNP}$?

## Depends on

None.

## Proof depends on

None.

## What would settle it

- A positive answer for $\mathsf{P}$: an exact polynomial-time decision procedure, which must cope with feasible sets whose points all need exponentially many bits.
- Membership in $\mathsf{NP}$, equivalently in $\mathsf{coNP}$, would follow from a polynomial-size certificate of feasibility verifiable in polynomial time.
- A negative answer: a hardness result placing SDFP outside $\mathsf{NP} \cap \mathsf{coNP}$ under a standard assumption, or a proof that it is hard for a class believed not to lie in $\mathsf{NP}$.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Ramana's exact duality theory gives, in the Turing model, that SDFP is in $\mathsf{NP}$ if and only if it is in $\mathsf{coNP}$, and that in the real-number model it lies in $\mathsf{NP}_{\mathbb{R}} \cap \mathsf{coNP}_{\mathbb{R}}$. Porkolab and Khachiyan show that SDFP is decidable in polynomial time when $n$ or $m$ is fixed, and give bounds on the bit length of solutions. The decision problem is in $\mathsf{PSPACE}$ through the existential theory of the reals. Linear programming, the diagonal special case, is in $\mathsf{P}$ ([Linear programming is in P (Khachiyan)](../../../../TheoryOfComputation/polynomial-time-problems/linear-programming-feasibility/lp-in-p.md)), whereas the ellipsoid method decides semidefinite feasibility only approximately. Strong duality needs a constraint qualification such as Slater's condition ([Semidefinite programming duality under Slater's condition](../../../../Combinatorics/polytopes-simplicial-complexes/lift-and-project-and-rounding-paradigms/sdp-duality-and-slater-qualification.md)).

## Sources

- M. V. Ramana, "An exact duality theory for semidefinite programming and its complexity implications", Mathematical Programming 77 (1997) 129–162.
- L. Porkolab and L. Khachiyan, "On the complexity of semidefinite programs", Journal of Global Optimization 10(4) (1997) 351–365, [doi:10.1023/A:1008203903341](https://doi.org/10.1023/A:1008203903341).
