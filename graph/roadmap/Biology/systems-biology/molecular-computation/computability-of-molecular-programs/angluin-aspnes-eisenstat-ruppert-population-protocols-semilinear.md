# Angluin-Aspnes-Eisenstat-Ruppert theorem: stably computable predicates of population protocols are semilinear

Every predicate stably computable by a population protocol is semilinear, that is, definable in Presburger arithmetic; together with the converse construction this characterizes population-protocol computability exactly.

Let $Q$ be a finite state set, $\Sigma\subseteq Q$ an input alphabet, $\delta:Q\times Q\to Q\times Q$ a transition function and $\omega:Q\to\{0,1\}$ an output map. A configuration is a multiset $C\in\mathbb N^Q$ with $|C|\ge 2$; an input $x\in\mathbb N^\Sigma$ with $|x|\ge 2$ gives the initial configuration $C_x=x$. An execution is fair if every configuration reachable from a configuration that occurs infinitely often also occurs infinitely often. The protocol stably computes $\psi:\mathbb N^\Sigma\to\{0,1\}$ if for every input $x$ every fair execution from $C_x$ reaches a configuration after which every agent's output is $\psi(x)$ forever.

**Theorem (Angluin, Aspnes, Eisenstat and Ruppert, 2007).** Under the hypotheses above, if $\psi$ is stably computable by a population protocol, then $\psi^{-1}(1)$ is semilinear, that is, a finite union of linear sets:

$$
\psi^{-1}(1)=\bigcup_{i=1}^{m}\Bigl\{\,b_i+\textstyle\sum_{j=1}^{k_i}n_j\,p_{ij}\;:\;n_1,\dots,n_{k_i}\in\mathbb N\,\Bigr\},\qquad b_i,p_{ij}\in\mathbb N^\Sigma .
$$

The converse, that every semilinear predicate is stably computable, is the theorem of Angluin, Aspnes, Diamadi, Fischer and Peralta stated on its own page; the two together give the exact characterization.

## Depends on

- [Angluin-Aspnes-Diamadi-Fischer-Peralta theorem: every Presburger-definable predicate is stably computable by a population protocol](angluin-et-al-presburger-predicates-population-protocols.md)

## Proof depends on

- [Dickson's lemma for finite products of well-quasi-orders](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/dickson-s-lemma.md)
- [Semilinear sets are the sets definable in Presburger arithmetic](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/semilinear-sets-are-the-presburger-definable-sets.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Population protocols, configurations, fair executions and stable output.
2. Dickson's lemma on N^Q and the structure of output-stable configurations.
3. Pumping argument: inputs with the same stable output differ by vectors from finitely many periodic directions, forcing semilinearity.
4. Semilinear sets as Presburger-definable sets; combination with the sufficiency theorem.

## Sources

- [D. Angluin, J. Aspnes, D. Eisenstat and E. Ruppert, *The computational power of population protocols*, Distributed Computing 20(4) (2007), 279-304.](https://doi.org/10.1007/s00446-007-0040-2)
