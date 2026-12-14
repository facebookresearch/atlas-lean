# BG simulation: fault-tolerant solvability of convergence tasks does not depend on the number of processes

In asynchronous shared memory, a convergence task is solvable by $n$ processes tolerating $f$ stopping failures exactly when it is solvable by any other number $n' > f$ of processes tolerating $f$ failures; in particular $f$-resilient solvability for $n > f$ processes is equivalent to wait-free solvability for $f + 1$ processes.

**Theorem (Borowsky, Gafni, Lynch and Rajsbaum, 2001).** A *convergence task* $[\mathcal L, \mathcal K, \Delta]$ consists of two complexes $\mathcal L$ and $\mathcal K$ (families of finite sets closed under taking subsets), the input and output complexes, and a map $\Delta$ carrying each simplex of $\mathcal L$ to a nonempty subcomplex of $\mathcal K$, monotone in the sense that $\Delta(L_0) \subseteq \Delta(L_1)$ whenever $L_0$ is a face of $L_1$. For each $n$, its $n$-port decision problem is the following: each of $n$ processes receives an input vertex, the set of inputs forming a simplex $S$ of $\mathcal L$ (two processes may receive the same vertex), and each process must output a vertex so that the set of outputs is a simplex of $\Delta(S)$. A system *guarantees $f$-failure termination* if, in every fair execution in which every process receives an input and at most $f$ processes stop, every process that does not stop decides; for $n$ processes, $(n - 1)$-failure termination is wait-free termination. Let $n, n' \ge 1$ and $0 \le f < \min\{n, n'\}$. If some asynchronous shared memory system of $n$ processes solves the $n$-port decision problem of $[\mathcal L, \mathcal K, \Delta]$ and guarantees $f$-failure termination, then some such system of $n'$ processes solves the $n'$-port decision problem and guarantees $f$-failure termination. This holds both for snapshot shared memory and for read/write shared memory.

## Expansion

The proof is the BG simulation. A system of $f + 1$ or more simulators runs a given $f$-resilient protocol for $n'$ processes: each simulator proposes, for every simulated process, the next step it believes that process takes, and the simulators agree on each simulated step through a *safe agreement* module, which is wait-free except that a simulator crashing inside its unsafe region may block one instance. A simulator is in the unsafe region of at most one instance at a time, so each crashed simulator blocks at most one simulated process, and at most $f$ simulated processes stop. Correctness is proved in the I/O automaton model with a forward simulation through an intermediate delayed specification and a backward simulation that justifies a multi-try snapshot strategy; the convergence-task statement then follows from a general fault-tolerant reducibility theorem. To prove the implication from $n$ to $n'$, the $n'$ real processes act as simulators of the given $n$-process protocol. Each simulated process obtains its input through the safe agreement instance for its first step, in which every simulator that has received its own input proposes that input; hence every simulated input is the input of some participating simulator, and a real process that stops before submitting its input contributes nothing. So the set $S'$ of simulated inputs is a face of the set $S$ of inputs of the participating real processes (the carrying invariant), and if fewer simulated processes start, the simulated execution is still an admissible execution with partial participation. Every real process that does not stop eventually observes a decision of some simulated process, since at most $f$ simulated processes are blocked and the simulated protocol guarantees $f$-failure termination; it adopts the decision of one simulated process. All adopted decisions come from a single simulated execution, so together they form a subset of a simplex of $\Delta(S') \subseteq \Delta(S)$, using monotonicity of $\Delta$ and the fact that $\Delta(S)$ is a complex, closed under subsets. The converse direction is the same argument with the roles of $n$ and $n'$ exchanged. The source applies the theorem to show, for example, that the $n$-process $k$-set agreement problem has no solution with $f$-failure termination when $f \ge k$.

Key unstated prerequisites needed before this node is ready for formalization:

- The I/O automaton model with fair executions, composition, and forward and backward simulation relations.
- Snapshot and read/write shared memory systems, decision problems given by input and output vector sets with a total relation, and $f$-failure termination.
- The safe agreement problem and a snapshot-based implementation of it with the one-blocked-instance property.
- The notion of fault-tolerant reducibility between decision problems and the general simulation theorem that it supports.

## Depends on

- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Atomic snapshot objects](../../shared-memory-objects/atomic-snapshot-objects.md)

## Proof depends on

- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Atomic snapshot objects](../../shared-memory-objects/atomic-snapshot-objects.md)
- [A wait-free atomic snapshot](../../shared-memory-objects/a-wait-free-atomic-snapshot.md)

## Sources

- Elizabeth Borowsky, Eli Gafni, Nancy Lynch and Sergio Rajsbaum, "The BG distributed simulation algorithm", *Distributed Computing* 14(3), 2001, 127–146, [https://doi.org/10.1007/pl00008933](https://doi.org/10.1007/pl00008933) (the theorem on convergence tasks derived from the simulation theorem, with its read/write version).
- Elizabeth Borowsky, Eli Gafni, Nancy Lynch and Sergio Rajsbaum, "The BG distributed simulation algorithm", submitted manuscript dated 3 January 2001, [https://groups.csail.mit.edu/tds/papers/Lynch/BGLR-sub.pdf](https://groups.csail.mit.edu/tds/papers/Lynch/BGLR-sub.pdf) (Theorem 8.1 and its read/write version stated after its proof; Section 8.1 for convergence tasks; Sections 3.1 and 3.2 for decision problems and $f$-failure termination; Theorem 6.10 and Theorem 7.5 for the general simulation theorems; Section 4 for safe agreement; Corollary 8.3 for set agreement; numbering may differ in the journal version).
