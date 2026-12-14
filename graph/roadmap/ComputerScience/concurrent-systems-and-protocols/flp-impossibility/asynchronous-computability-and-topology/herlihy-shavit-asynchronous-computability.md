# Herlihy–Shavit asynchronous computability theorem

A decision task has a wait-free protocol for asynchronous processes that communicate by reading and writing shared memory if and only if some chromatic subdivision of its input complex admits a color-preserving simplicial map to its output complex that agrees with the task specification.

**Theorem (Herlihy and Shavit, 1999).** Consider $N = n + 1$ asynchronous processes $P_0, \dots, P_n$, any number of which may fail by halting, that communicate through shared read/write memory (equivalently, an atomic snapshot memory, since the source notes that the usual read/write memory models implement each other wait-free). A *decision task* $\langle I, O, \Delta \rangle$ consists of a set $I$ of input vectors, a set $O$ of output vectors and a relation $\Delta \subseteq I \times O$; each vector has $n + 1$ components, each a value or the symbol $\bot$ (the process does not participate), with at least one component different from $\bot$, and the analysis assumes $I$ finite. A protocol *wait-free solves* the task if, in every execution in which at most $n$ processes fail, no process takes infinitely many steps without finishing, and the partial output vector of the processes that have finished (with $\bot$ for all others) is a *coordinate restriction* of some vector in $\Delta(\vec I)$, that is, it agrees with that vector on the finished processes, where $\vec I$ is the partial input vector of the processes that have started. (Restriction to an arbitrary subset of coordinates is meant, not an initial prefix: for instance process $2$ may be the only one to finish first.) The set $I$ is closed under replacing components by $\bot$ (partial participation), and $\Delta$ is defined on all such partial input vectors. In the topological representation, the input complex $\mathcal I$ and the output complex $\mathcal O$ have as vertices the pairs (process, value) occurring in the vectors of $I$ and $O$, and as simplexes the sets of non-$\bot$ components of these vectors; both are colored by process names, and $\Delta$ carries each input simplex to a set of output simplexes. A *chromatic subdivision* $\sigma(\mathcal I)$ is a subdivision of $\mathcal I$ together with a coloring of its vertices by process names that is *proper* (the vertices of each simplex have distinct colors) and *carrier-respecting* on all faces: for every simplex $S$ of $\sigma(\mathcal I)$, the colors of $S$ are among the colors of its carrier $\operatorname{carrier}(S, \mathcal I)$, the smallest simplex of $\mathcal I$ containing $S$, and each face of $\mathcal I$ is subdivided by a subcomplex of $\sigma(\mathcal I)$. Then the task has a wait-free protocol using read/write memory if and only if there are a chromatic subdivision $\sigma$ of $\mathcal I$ and a color-preserving simplicial map

$$
\mu : \sigma(\mathcal I) \to \mathcal O \quad \text{such that} \quad \mu(S) \in \Delta(\operatorname{carrier}(S, \mathcal I)) \ \text{for every simplex } S \text{ of } \sigma(\mathcal I).
$$

## Expansion

Necessity: put a wait-free protocol in a normal form in which, for a fixed number of asynchronous rounds, each process writes its whole local state to its entry of a snapshot array and then scans the array, and finally applies a decision map. The global states reachable after these rounds form a protocol complex; a connectivity argument by induction on skeletons shows that this complex contains, as a span of the input complex, a chromatic subdivision of $\mathcal I$, and composing the span with the decision map gives $\mu$. Sufficiency: iterate the standard chromatic subdivision of $\mathcal I$, solve the simplex agreement task on the iterated subdivision with read/write memory, show that for enough iterations the iterated standard chromatic subdivision admits a color-preserving and carrier-preserving simplicial map *to* any given chromatic subdivision (no surjectivity is needed or claimed), and finish by applying $\mu$.

Key unstated prerequisites needed before this node is ready for formalization:

- Geometric and abstract simplicial complexes, subdivisions, carriers, colorings and color-preserving simplicial maps, with the correspondence between the vector formulation of tasks and the topological one.
- The normal form of wait-free read/write protocols as iterated write-and-scan rounds over atomic snapshot memory, with the wait-free implementation of snapshots from registers.
- Connectivity of complexes and the extension lemma that turns sufficiently connected protocol complexes into spans of the input complex.
- The standard chromatic subdivision, the simplex agreement task, and a chromatic simplicial approximation result for iterated standard chromatic subdivisions.

## Depends on

- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Atomic snapshot objects](../../shared-memory-objects/atomic-snapshot-objects.md)

## Proof depends on

- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Atomic snapshot objects](../../shared-memory-objects/atomic-snapshot-objects.md)
- [A wait-free atomic snapshot](../../shared-memory-objects/a-wait-free-atomic-snapshot.md)

## Sources

- Maurice Herlihy and Nir Shavit, "The topological structure of asynchronous computability", *Journal of the ACM* 46(6), 1999, 858–923, [https://doi.org/10.1145/331524.331529](https://doi.org/10.1145/331524.331529) (Theorem 3.1, the asynchronous computability theorem; Definitions 2.7, 2.9, 2.29 and 2.34 for tasks, wait-free solvability, chromatic subdivisions and the topological task representation; Theorem 4.23 for necessity and Theorem 5.30 for sufficiency).
