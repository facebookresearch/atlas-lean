# NP-hardness of exact Bayesian-network probabilities

Use the input format of the positive marginal decision problem. Let $O$ be the following
function from bitstrings to pairs of natural numbers. On a bitstring that decodes to a valid
instance $(N,(i,x))$ of that problem, with joint law $P$ and query node $X$, $O$ returns the
pair $(a,b)$ with $b>0$, $\gcd(a,b)=1$ and $a/b=P(X=x)$, that is, $P(X=x)$ in lowest terms.
On every other bitstring, including one whose parse fails or that describes a malformed
instance, $O$ returns $(0,1)$.

Computing $O$ is NP-hard under polynomial-time Turing reductions: every decision problem in
NP is solved in deterministic polynomial time by an oracle machine, with adaptive queries
and a polynomial cap on their length, whose oracle is $O$ with answers in
$\mathbb N\times\mathbb N$.

## Depends on

- [Positive marginal decision problem for a Bayesian network](positive-marginal-decision-problem.md)
- [Bayesian network](../bayesian-networks/bayes-net.md)
- [Joint distribution of a Bayesian network](../bayesian-networks/joint-2.md)
- [Marginal on a finite set of nodes as a filtered sum](../bayesian-networks/marginal-coe.md)
- [Binary size of a rational number](../../../../GameTheory/noncooperative-games/rat-bit-length.md)
- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [The complexity class NP](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [Evaluation of an oracle machine with adaptive queries](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/eval-oracle.md)

## Proof depends on

- [Deciding positivity of a Bayesian-network marginal is NP-complete](positive-marginal-np-complete.md)
- [Reduction correctness for arbitrary CNF formulas](../../../../TheoryOfComputation/np-completeness/cooper-s-reduction-sat-to-positive-probability-i/cnf-sat-iff-out-prob-pos.md)

## Remarks

The source's claims beyond the statement above. Cozman and Mauá define exact inference with
evidence: given the network, a query and values for a set of evidence nodes, compute the
posterior probability of the query given the evidence (pp. 3519–3520, definition of
$\mathrm{INF}(B,Q,E)$). Roth treats the marginal without evidence as the most restricted
case of that posterior computation (§4.2, p. 616, before Theorem 4.2).

## Related topics

- [Polynomial-time Turing (Cook) reduction](../../../../TheoryOfComputation/randomized-and-quantum-complexity/interactive-proofs-and-arthur-merlin-protocols/interactive-proofs/closure-of-ip-under-reductions/polynomial-time-turing-reduction.md) for a decision oracle rather than a numerical one.

## Sources

- F. G. Cozman and D. D. Mauá, [*Bayesian Networks Specified Using Propositional and Relational Constructs: Combined, Data, and Domain Complexity*](https://cdn.aaai.org/ojs/9680/9680-13-13208-1-2-20201228.pdf), AAAI 2015, pp. 3519–3520, Basic Concepts and the definition of $\mathrm{INF}(B,Q,E)$: rational tables and evidence queries.
- `MathlibExt.GameTheory.ExplicitGame.ratBitLength`, in `library/MathlibExt/GameTheory/ExplicitGame.lean`: the size convention for rational outputs in lowest terms.
- D. Roth, [*On the Hardness of Approximate Reasoning*](https://www.ijcai.org/Proceedings/93-1/Papers/086.pdf), IJCAI 1993, §4.2, p. 616, before Theorem 4.2: the marginal as the case of posterior inference without evidence.
- L. Sturlaugson and J. W. Sheppard, [*Inference Complexity in Continuous Time Bayesian Networks*](https://proceedings.mlr.press/r12/university14k.html), UAI 2014, §2.4, Theorem 2.1 and the end of its proof: hardness of exact computation for ordinary Bayesian networks.
