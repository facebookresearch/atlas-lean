# Simulation is reversed by the end-marked record encoding

Fix a finite label-indexed BPA presentation with nonempty action sets. Use its end-marked record encoding: $e$ is fresh, $t_0$ is closed, each process-variable record has the extra field $e:t_0$, and the terminal record is $t\triangleq\mathsf N\{e:t_0\}$. For all process words $p,q$, including the empty word,

$$p\preceq q\quad\Longleftrightarrow\quad E(q,t)\leq E(p,t).$$

Here $q$ simulates $p$ on the left, and the encoded words are compared by coinductive structural subtyping on the right.

## Depends on

- [Record encoding with a fresh end marker](marked-record-encoding.md)
- [Simulation between BPA process words](process-simulation.md)
- [Coinductive structural subtyping](structural-subtyping.md)

## Proof depends on

- [One step of a label-indexed BPA process](process-step.md)
- [Continuation translation of concatenated BPA words](word-translation-concatenation.md)

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, Theorem 2.3 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
