# Amarilli-Bourhis-Senellart: probabilistic query evaluation on bounded-treewidth instances

Monadic second-order queries are evaluated on tuple-independent instances of bounded treewidth in linear time through bounded-treewidth provenance circuits, and some first-order query is #P-hard on every treewidth-constructible graph class of unbounded treewidth.

**Theorem (Amarilli, Bourhis and Senellart, 2015 and 2016).** Instances are finite relational instances over a fixed signature; their treewidth is that of their Gaifman graph. A tuple-independent probabilistic instance annotates each fact with an independent probability; facts of probability $0$ may be used to make facts irrelevant.

1. For every fixed Boolean MSO sentence $q$ and every fixed $k$, given a tuple-independent probabilistic instance $I$ of treewidth at most $k$, the probability of $q$ on $I$ can be computed using $O(\lvert I \rvert)$ arithmetic operations (unit-cost arithmetic; with exact rational arithmetic the bit cost is polynomial), a tree decomposition of width at most $k$ being computed first in linear time. Moreover the lineage of $q$ on $I$ is represented by a Boolean circuit of size $O(\lvert I \rvert)$ and treewidth bounded by a function of $q$ and $k$, by an OBDD of size polynomial in $\lvert I \rvert$, and by a d-DNNF of size $O(\lvert I \rvert)$.
2. Call a class $\mathcal C$ of graphs *treewidth-constructible* if there is an algorithm that, given $k$ in unary, outputs in time polynomial in $k$ a graph of $\mathcal C$ of treewidth at least $k$. There is a Boolean first-order sentence $q$ over a signature with a single binary relation such that, for every treewidth-constructible class $\mathcal C$, the probabilistic evaluation of $q$ on tuple-independent instances whose underlying graph is in $\mathcal C$ is $\#\mathsf{P}$-hard under randomized polynomial-time reductions.

## Expansion

Item 1 encodes the instance, along a tree decomposition of width $k$, as a labelled tree over an alphabet depending only on $k$ and the signature, and translates $q$ into a deterministic bottom-up tree automaton over such encodings; making each transition depend on the presence of the facts introduced at the node turns the run into a provenance circuit whose structure follows the tree, hence has bounded treewidth, and the circuit's probability is computed by message passing over its tree decomposition. A bounded-treewidth circuit yields an OBDD of polynomial size by a variable order following the decomposition, and the automaton construction yields a linear-size d-DNNF directly. Item 2 relies on polynomial bounds for extracting planar grids as topological minors from graphs of large treewidth: from an instance of a $\#\mathsf{P}$-hard counting problem on planar graphs of maximum degree three one builds, in randomized polynomial time, a graph of $\mathcal C$ that contains the input as a topological minor, assigns probability $0$ to the irrelevant edges and suitable probabilities to the others, and recovers the count from the probability of the fixed query $q$, which detects the subdivided structure.

Key unstated prerequisites needed before this node is ready for formalization:

- Tree encodings of bounded-treewidth instances and tree automata for MSO sentences.
- Provenance circuits, their treewidth, and probability computation, OBDD and d-DNNF compilation for bounded-treewidth circuits.
- Polynomial grid-minor extraction from high-treewidth graphs.

## Depends on

- [Tuple-independent probabilistic databases and query probability](../tuple-independent-probabilistic-databases.md)
- [The counting class $\#P$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)

## Proof depends on

- [Tuple-independent probabilistic databases and query probability](../tuple-independent-probabilistic-databases.md)
- [Universality of provenance polynomials](../../provenance-and-incremental-maintenance/universality-of-provenance-polynomials.md)
- [Courcelle's theorem: linear-time $\mathrm{MSO}_2$ model checking on bounded treewidth](../../../../TheoryOfComputation/fine-grained-complexity/parameterized-treewidth-and-kernelization/courcelle-theorem-mso2-linear-time.md)
- [The counting class $\#P$](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/sharp-p.md)

## Sources

- A. Amarilli, P. Bourhis and P. Senellart, "Provenance circuits for trees and treelike instances", Automata, Languages, and Programming (ICALP 2015), Lecture Notes in Computer Science 9135, Springer, 2015, pp. 56–68, [doi:10.1007/978-3-662-47666-6_5](https://doi.org/10.1007/978-3-662-47666-6_5) (linear-size bounded-treewidth provenance circuits and linear-time probability evaluation for MSO queries).
- A. Amarilli, P. Bourhis and P. Senellart, "Tractable lineages on treelike instances: limits and extensions", Proceedings of the 35th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2016), pp. 355–370, [doi:10.1145/2902251.2902301](https://doi.org/10.1145/2902251.2902301) (the hardness result for unbounded-treewidth classes and the OBDD and d-DNNF representations, stated in the abstract).
