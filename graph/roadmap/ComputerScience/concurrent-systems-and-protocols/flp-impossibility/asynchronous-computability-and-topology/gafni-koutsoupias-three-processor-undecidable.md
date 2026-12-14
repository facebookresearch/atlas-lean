# Wait-free solvability of three-process tasks is undecidable

No algorithm decides, given a finite task for three processes, whether the task has a wait-free solution in the asynchronous read/write shared-memory model; the same holds for any larger number of processes, so wait-free solvable tasks have no recursive characterization.

**Theorem (Gafni and Koutsoupias, 1998).** Consider asynchronous processes that communicate by reading and writing shared memory, any number of which may fail by halting. A *finite task* for $N$ processes is a decision task $\langle I, O, \Delta \rangle$ given by finite sets $I$ and $O$ of input and output vectors with $N$ components and a relation $\Delta \subseteq I \times O$ specifying the allowed outputs for each input vector, as in the [Herlihy–Shavit asynchronous computability theorem](herlihy-shavit-asynchronous-computability.md). Tasks include partial participation: $I$ is closed under replacing components by $\bot$, and $\Delta$ is defined on the resulting partial vectors. There is no algorithm that takes as input a finite task for three processes and decides whether the task is wait-free solvable in this model, and for every $N \ge 3$ there is none that decides this for finite tasks for $N$ processes. Consequently the class of wait-free solvable finite tasks is not recursive (has no decidable characterization). It is recursively enumerable: one can enumerate the finite iterated chromatic subdivisions of the input complex and the finitely many color-preserving maps from each to the output complex and check the finite carrier condition, so solvability is semi-decidable; the theorem concerns decidability, not the existence of finite certificates. The source states that the impossibility also applies to other shared-memory models, such as the comparison-based model.

## Expansion

A formal proof reduces an undecidable problem of combinatorial topology to wait-free solvability. Contractibility of an edge loop in a finite two-dimensional simplicial complex is undecidable, because the word problem for finitely presented groups is undecidable and every finite presentation is realized as the fundamental group of a finite two-complex. For three processes, the asynchronous computability theorem expresses solvability as the existence of a chromatic subdivision of the input complex with a color-preserving simplicial map to the output complex respecting the task specification. A generic loop in an uncolored two-complex does not directly give color-preserving maps, so the source uses a coloring construction: from a complex and a loop it builds a chromatic output complex and a finite three-process task whose specification on the faces of the input triangle (partial participation) forces the boundary of the subdivided input triangle to be mapped, color-preservingly, onto a chromatic version of the loop, so that the task is solvable exactly when the loop is contractible. Tasks for $N > 3$ processes are obtained by padding: the additional processes have a single dummy input, their outputs are unconstrained, and the allowed outputs of the three distinguished processes do not depend on whether the dummy processes participate or fail immediately, so solvability of the padded task is equivalent to solvability of the three-process task.

Key unstated prerequisites needed before this node is ready for formalization:

- An encoding of finite tasks as finite data, so that decidability of wait-free solvability is a well-posed question.
- Undecidability of the word problem for finitely presented groups and its translation into undecidability of loop contractibility in finite two-complexes.
- The topological characterization of wait-free solvability for three processes, including simplicial approximation for maps of subdivided triangles.
- A padding argument transferring undecidability from three processes to any number $N \ge 3$.

## Depends on

- [Herlihy–Shavit asynchronous computability theorem](herlihy-shavit-asynchronous-computability.md)
- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)

## Proof depends on

- [Herlihy–Shavit asynchronous computability theorem](herlihy-shavit-asynchronous-computability.md)
- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)

## Sources

- Eli Gafni and Elias Koutsoupias, "Three-processor tasks are undecidable", *SIAM Journal on Computing* 28(3), 1998, 970–983, [https://doi.org/10.1137/s0097539796305766](https://doi.org/10.1137/s0097539796305766) (main theorem, stated in the abstract).
- Eric Ruppert, "Determining consensus numbers", *SIAM Journal on Computing* 30(4), 2000, 1156–1168, [https://doi.org/10.1137/s0097539797329439](https://doi.org/10.1137/s0097539797329439) (Section 1, which recalls that Gafni and Koutsoupias showed there is no algorithm determining whether a given task for three processes can be solved by read/write registers in a wait-free manner).
