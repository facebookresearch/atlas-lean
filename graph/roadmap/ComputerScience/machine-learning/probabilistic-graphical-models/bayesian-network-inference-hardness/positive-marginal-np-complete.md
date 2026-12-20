# Deciding positivity of a Bayesian-network marginal is NP-complete

The following decision problem is NP-complete under polynomial-time many-one reductions.
Given a binary Bayesian network with joint law $P$, a node $X$ and a bit $x$, decide
whether $P(X=x)>0$. The input gives the graph and all conditional probability tables
explicitly, with rational entries encoded in binary.

In other words, this problem belongs to NP and every decision problem in NP has a
polynomial-time many-one reduction to it.

## Expansion

- Proof prerequisite: Convert the output of the polynomial-time construction `reduceBN` from its unary network code to the binary node list and last-node query for value $1$, proving that the conversion takes polynomial time and preserves positivity.

## Depends on

- [Positive marginal decision problem for a Bayesian network](positive-marginal-decision-problem.md)
- [Bayesian network](../bayesian-networks/bayes-net.md)
- [Joint distribution of a Bayesian network](../bayesian-networks/joint-2.md)
- [Marginal on a finite set of nodes as a filtered sum](../bayesian-networks/marginal-coe.md)
- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)
- [NP-complete decision problems](../../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [Factorization of a Bayesian network](../bayesian-networks/joint-eq-prod-2.md)
- [3SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)
- [Cook–Levin theorem: SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)
- [The reduction map on bit strings](../../../../TheoryOfComputation/np-completeness/cooper-s-reduction-sat-to-positive-probability-i/reduce-bn.md)
- [Cooper's network is well-formed](../../../../TheoryOfComputation/np-completeness/cooper-s-reduction-sat-to-positive-probability-i/cooper-net-well-formed.md)
- [Reduction correctness for arbitrary CNF formulas](../../../../TheoryOfComputation/np-completeness/cooper-s-reduction-sat-to-positive-probability-i/cnf-sat-iff-out-prob-pos.md)

## Sources

- `Cslib.Complexity.Cooper.cnfSat_iff_outProb_pos` in `library/CSLibExt/Computability/Complexity/Karp/Cooper.lean` for gate correctness on arbitrary CNF formulas, including the empty cases. `Cslib.Complexity.Karp.isPolyTime_reduceBN` in `library/CSLibExt/Computability/Complexity/Karp/CooperEmitMachine.lean` gives the polynomial-time bound for the unary output format only.
- J. Wang, J. Byrnes, M. Valtorta and M. Huhns, [*On the combination of logical and probabilistic models for information analysis*](https://cse.sc.edu/~mgv/papers/wangValtortaAPIN.pdf), Applied Intelligence 36 (2012), §3.1, PIBNETD: NP-completeness for a specified value.
- S. Szeider, [*Limits of Preprocessing*](https://cdn.aaai.org/ojs/7816/7816-13-11344-1-2-20201228.pdf), AAAI 2011, p. 97, Bayesian Reasoning, before Theorem 7 and in its proof: the Boolean case with query value true and the reduction for CNF formulas.
- L. Sturlaugson and J. W. Sheppard, [*Inference Complexity in Continuous Time Bayesian Networks*](https://proceedings.mlr.press/r12/university14k.html), UAI 2014, §2.4, proof of Theorem 2.1: the polynomial-time reduction from 3-SAT for ordinary Bayesian networks.
- Original reference for the reduction: G. F. Cooper, [*The computational complexity of probabilistic inference using Bayesian belief networks*](https://doi.org/10.1016/0004-3702(90)90060-D), Artificial Intelligence 42 (1990), pp. 393–405, §4 (not read; unverified).
