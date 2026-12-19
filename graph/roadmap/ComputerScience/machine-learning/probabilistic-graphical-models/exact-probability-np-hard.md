# NP-hardness of exact Bayesian-network probabilities

Take a binary Bayesian network, a node $X$ and a bit $x$ as in the positive marginal decision
problem, with an explicit graph and binary-encoded rational tables. Let $P$ be the joint law.
The input also specifies an event $A$ of positive probability by assigning values to a
possibly empty set of evidence nodes. The required output is the exact posterior
$P(X=x\mid A)$, given by its binary numerator and positive binary denominator in lowest terms.

This computation is NP-hard under polynomial-time Turing reductions, even without evidence,
when the output is the marginal $P(X=x)$. That is, every decision problem in NP can be
solved in deterministic polynomial time with an oracle returning these exact probabilities,
even if all queries have empty evidence.

## Depends on

- [Positive marginal decision problem for a Bayesian network](positive-marginal-decision-problem.md)
- [Bayesian network](bayesian-networks/bayes-net.md)
- [Joint distribution of a Bayesian network](bayesian-networks/joint-2.md)
- [Marginal on a finite set of nodes as a filtered sum](bayesian-networks/marginal-coe.md)
- [Probability of evidence in a Bayesian network](../bayesian-inference-and-sampling/likelihood-weighting-as-importance-sampling-for/evidence-prob.md)
- [Posterior mean in a Bayesian network](../bayesian-inference-and-sampling/likelihood-weighting-as-importance-sampling-for/posterior-mean.md)
- [Binary size of a rational number](../../../GameTheory/noncooperative-games/rat-bit-length.md)
- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [The complexity class NP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Evaluation of an oracle machine with adaptive queries](../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/eval-oracle.md)

## Proof depends on

- [Deciding positivity of a Bayesian-network marginal is NP-complete](positive-marginal-np-complete.md)
- [Reduction correctness for arbitrary CNF formulas](../../../TheoryOfComputation/np-completeness/cooper-s-reduction-sat-to-positive-probability-i/cnf-sat-iff-out-prob-pos.md)
- [Empty evidence has probability one](../bayesian-inference-and-sampling/likelihood-weighting-as-importance-sampling-for/evidence-prob-empty.md)

## Related topics

- [Polynomial-time Turing (Cook) reduction](../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs/closure-of-ip-under-reductions/polynomial-time-turing-reduction.md) for a decision oracle rather than a numerical one.

## Sources

- F. G. Cozman and D. D. Mauá, [*Bayesian Networks Specified Using Propositional and Relational Constructs: Combined, Data, and Domain Complexity*](https://cdn.aaai.org/ojs/9680/9680-13-13208-1-2-20201228.pdf), AAAI 2015, pp. 3519–3520, Basic Concepts and the definition of $\mathrm{INF}(B,Q,E)$: rational tables and evidence queries.
- `MathlibExt.GameTheory.ExplicitGame.ratBitLength`, in `library/MathlibExt/GameTheory/ExplicitGame.lean`: the size convention for rational outputs in lowest terms.
- D. Roth, [*On the Hardness of Approximate Reasoning*](https://www.ijcai.org/Proceedings/93-1/Papers/086.pdf), IJCAI 1993, §4.2, p. 616, before Theorem 4.2: the marginal as the case of posterior inference without evidence.
- L. Sturlaugson and J. W. Sheppard, [*Inference Complexity in Continuous Time Bayesian Networks*](https://proceedings.mlr.press/r12/university14k.html), UAI 2014, §2.4, Theorem 2.1 and the end of its proof: hardness of exact computation for ordinary Bayesian networks.
