# Positive marginal decision problem for a Bayesian network

The input consists of a finite Bayesian network on binary variables, a node $X$ of the network
and a bit $x$. It gives the directed acyclic graph explicitly, together with a conditional
probability table for each node. For every assignment to the parents, the table lists the two
probabilities of the node's values. They are nonnegative rationals summing to one, given by
binary numerators and positive binary denominators. A root has one row, for the empty parent
assignment.

The decision problem accepts exactly the encodings of such inputs for which $P(X=x)>0$.
Here $P$ is the joint law of the network and $P(X=x)$ sums the probabilities of all full
assignments that give $X$ the value $x$. There is no evidence to condition on.

## Depends on

- [Bayesian network](bayesian-networks/bayes-net.md)
- [Joint distribution of a Bayesian network](bayesian-networks/joint-2.md)
- [Marginal on a finite set of nodes as a filtered sum](bayesian-networks/marginal-coe.md)
- [Decision problems](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)

## Related topics

- [BN positivity (Cooper's PIBNETD)](../../../TheoryOfComputation/np-completeness/cooper-s-reduction-sat-to-positive-probability-i/bn-pos-dec.md)

## Sources

- F. G. Cozman and D. D. Mauá, [*Bayesian Networks Specified Using Propositional and Relational Constructs: Combined, Data, and Domain Complexity*](https://cdn.aaai.org/ojs/9680/9680-13-13208-1-2-20201228.pdf), AAAI 2015, p. 3519, Basic Concepts: the graph and explicit rational tables.
- D. D. Mauá, C. P. de Campos, A. Benavoli and A. Antonucci, [*Probabilistic Inference in Credal Networks: New Complexity Results*](https://www.jair.org/index.php/jair/article/download/10893/25979), Journal of Artificial Intelligence Research 50 (2014), §3.3, p. 616: the binary representation of a rational number.
- J. Wang, J. Byrnes, M. Valtorta and M. Huhns, [*On the combination of logical and probabilistic models for information analysis*](https://cse.sc.edu/~mgv/papers/wangValtortaAPIN.pdf), Applied Intelligence 36 (2012), §3.1, PIBNETD: the query with a specified value.
