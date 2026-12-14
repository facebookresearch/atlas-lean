# Castañeda–Rajsbaum: wait-free renaming with $2n$ names exists iff $n + 1$ is not a prime power

For n + 1 asynchronous processes running symmetric (anonymous) wait-free protocols, renaming into the 2n names 0, 1, ..., 2n − 1 is possible exactly when n + 1 is not a prime power; for prime powers 2n + 1 names are needed, and the Attiya et al. bound of 2n + 1 names always suffices.

**Theorem (Castañeda and Rajsbaum, 2010 and 2012).** Let $n \ge 1$ and consider $n + 1$ asynchronous processes that communicate through read/write shared memory and may fail by halting, with wait-free protocols. In the *renaming task*, each participating process starts with a distinct input name from a large totally ordered name space and must choose an output name in $\{0, 1, \dots, K\}$ so that no two processes choose the same output name; the requirement holds in every execution and for every set of participating processes (partial participation). A protocol is *symmetric* (anonymous) if all processes run the same code, in which a process's input name is its only distinguishing data, and the protocol is equivariant under renaming of process indices: applying any permutation of the process indices to an execution yields an execution in which each process with a given input name chooses the same output name. Processes may use their indices to address shared registers, but the chosen name may not depend on them except through this equivariance; without such a condition, choosing the process index as output name would solve renaming with $K = n$. Then:

1. (upper bound; JACM 2012) if $n + 1$ is not a prime power, there is a symmetric wait-free renaming protocol with $K = 2n - 1$, that is, with $2n$ output names;
2. (lower bound; Distributed Computing 2010) if $n + 1$ is a prime power, every symmetric wait-free renaming protocol has $K \ge 2n$, that is, needs at least $2n + 1$ output names;
3. (comparison) for every $n$ the protocol of Attiya, Bar-Noy, Dolev, Peleg and Reischuk solves the task with $K = 2n$; item 1 improves it by one name when $n + 1$ is not a prime power, and whether fewer than $2n$ names suffice in that case is not part of this statement.

## Expansion

The proof uses the equivalence between renaming with $K = 2n - 1$ and *weak symmetry breaking*: processes have no inputs other than their names and output $0$ or $1$, and in every execution in which all processes participate, at least one process decides $0$ and at least one decides $1$. For item 1, a wait-free weak symmetry breaking protocol corresponds to a chromatic subdivision of the $n$-simplex realizable by iterated immediate snapshot rounds, with a binary output labeling that is symmetric on faces of equal dimension, as equivariance requires, and has no monochromatic $n$-simplex; such a labeling is built when the binomial coefficients $\binom{n+1}{i}$, $1 \le i \le n$, have greatest common divisor $1$, which happens exactly when $n + 1$ is not a prime power. For item 2, the companion article shows by an index (counting) argument modulo the prime that every symmetric binary labeling of such a subdivision has a monochromatic simplex when $n + 1$ is a prime power.

Key unstated prerequisites needed before this node is ready for formalization:

- Wait-free read/write protocols, partial participation and the renaming and weak symmetry breaking tasks.
- Symmetric (index-equivariant) protocols and the induced symmetry of output labelings.
- Chromatic subdivisions realized by iterated immediate snapshot executions.
- The arithmetic of $\gcd\{\binom{n+1}{i} : 1 \le i \le n\}$ and the counting argument modulo a prime.

## Depends on

- [Asynchronous renaming with $n + t$ names under $t < n/2$ crash failures](attiya-et-al-asynchronous-renaming.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)

## Proof depends on

- [Asynchronous renaming with $n + t$ names under $t < n/2$ crash failures](attiya-et-al-asynchronous-renaming.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Herlihy–Shavit asynchronous computability theorem](herlihy-shavit-asynchronous-computability.md)
- [Immediate snapshot schedules and iterated immediate snapshot executions](../../shared-memory-objects/iterated-immediate-snapshot-and-set-agreement/immediate-snapshot-schedules-and-iterated-immediate-snapshot-executions.md)

## Sources

- Armando Castañeda and Sergio Rajsbaum, "New combinatorial topology bounds for renaming: the upper bound", *Journal of the ACM* 59(1), 2012, Article 3, [https://doi.org/10.1145/2108242.2108245](https://doi.org/10.1145/2108242.2108245) (item 1: the protocol with $2n$ names when $n + 1$ is not a prime power).
- Armando Castañeda and Sergio Rajsbaum, "New combinatorial topology bounds for renaming: the lower bound", *Distributed Computing* 22(5–6), 2010, 287–301, [https://doi.org/10.1007/s00446-010-0108-2](https://doi.org/10.1007/s00446-010-0108-2) (item 2: the lower bound for prime powers, with the symmetric model).
