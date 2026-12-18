# Decidability and complexity of bounded delta-SMT

This node collects the δ-decidability results of Gao, Avigad and Clarke for bounded first-order formulas over the
reals.

## Expansion

1. **δ-decidability.** The finite-net lemma supplies correctness once a suitable net and rational evaluations are available. Establish the effective construction, including computable uniform moduli on the closed rational boxes, and state the full bounded existential δ-decision theorem for finite Type-2 computable signatures and every positive rational δ. Account for the inclusion of exp, sin, and computable solution maps of Lipschitz initial-value problems, with solutions defined throughout the required domains.
2. **Complexity.** Uniform boundedness specifies the input class. Establish the polynomial bound on sample descriptions and the oracle evaluation step giving the $\mathsf{NP}^{\mathsf C}$ upper bound for $\mathsf P\subseteq\mathsf C\subseteq\mathsf{PSPACE}$. Give the $\mathsf{NP}$ upper bound for polynomial-time functions and the hardness reduction for signatures that can encode Boolean satisfiability, such as real arithmetic with exp and sin. Give the $\mathsf{PSPACE}$ upper bound for the Lipschitz ODE setting over compact domains and the hardness argument for a signature attaining it. Provide separate bounds for formulas with quantifier alternation.
3. **Contrast.** Supply a proof of undecidability of exact, unrestricted satisfiability over real arithmetic expanded by sine. Section 1 states the contrast and cites prior work without proving it.
4. **Interval constraint propagation.** The pruning page specifies contraction, consistency with the interval enclosure, and preservation of exact zeros. Establish termination and the δ-completeness characterization for conjunctive bounded formulas at a suitable precision $\varepsilon>0$ for each rational $\delta>0$, with the branching and stopping assumptions explicit. Distinguish sufficiency from the scope of the necessity argument: the source gives counterexamples showing that dropping any one condition can invalidate the guarantee. Establish the extension to DPLL with ICP by Boolean abstraction and theory checks on conjunctions.

**Statement prerequisite:** A standalone definition of a Turing machine. The Type-2 computability page describes access to a function oracle but does not supply that standalone definition.

## Depends on


- [delta-weakening and delta-complete decision procedures](delta-weakening-and-delta-complete-decision-procedures.md)
- [Type-2 computable real functions](../type-two-computable-real-functions.md)
- [Uniformly bounded existential SMT classes](../uniformly-bounded-existential-smt-classes.md)
- [Well-defined equality pruning on bounded boxes](../well-defined-equality-pruning.md)

## Proof depends on

- [Correctness of the finite-net test for bounded delta-SMT](../bounded-delta-smt-finite-net-test.md)

## Sources

- delta-Complete Decision Procedures for Satisfiability over the Reals — S. Gao, J. Avigad, E. M. Clarke, LNAI 7364, 2012, Theorem 3.1, Definition 3.3, Theorem 3.2, Corollaries 3.1 and 3.2, Theorem 4.2 and Sec. 4; undecidability with sine, Sec. 1. <http://www.cs.cmu.edu/~sicung/papers/cade2012.pdf>
