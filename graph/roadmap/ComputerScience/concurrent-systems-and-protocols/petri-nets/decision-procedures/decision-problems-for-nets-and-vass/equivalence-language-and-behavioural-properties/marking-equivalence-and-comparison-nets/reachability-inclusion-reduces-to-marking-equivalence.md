# Reachability set inclusion reduces to marking equivalence

For marked Petri nets with arbitrary arc weights, there is a many-one reduction from reachability set inclusion to marking equivalence. Both problems take the pair codes of marking equivalence and reject malformed inputs. The place count is part of the input.

Specifically, a multi-stack machine computes a total function on binary natural numbers that sends a valid code for $(A,B)$ to a code for Hack's comparison nets $(D,E)$ and sends malformed inputs to the rejected code $0$. For every such pair of nets $A,B$ on the same indexed places, writing $R$ for the reachability set,

$$
R(A)\subseteq R(B)\quad\Longleftrightarrow\quad R(D)=R(E).
$$

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../../reachability-set-and-reachability-graph.md)
- [Marking equivalence of Petri nets](marking-equivalence.md)
- [Hack's comparison nets](hack-comparison-nets.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Reachability sets of Hack's comparison nets](reachable-markings-of-comparison-nets.md)
- [Recursive functions are Turing-computable](../../../../../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)

## Sources

- Michel Henri Theodore Hack, [*Decidability Questions for Petri Nets*](https://dspace.mit.edu/server/api/core/bitstreams/a55d3a10-0dfc-476c-a56e-282be9357f75/content), MIT PhD thesis, 1976, §7.1, p. 113, and §7.4, Theorem 7.3 and its proof, pp. 122–125, for the reduction and the equivalence. The pair codes and treatment of malformed inputs specify the representation here.
