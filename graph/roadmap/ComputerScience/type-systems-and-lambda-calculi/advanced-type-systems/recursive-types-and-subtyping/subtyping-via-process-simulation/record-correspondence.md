# Simulation is reversed by the empty-terminal record encoding

Fix a finite label-indexed BPA presentation, with a nonempty set of action alternatives for each variable. Let $E(p,t)$ be its encoding by record types with terminal type $t\triangleq\mathsf N\{\}$. For all process words $p,q$, empty words included,

$$p\preceq q\quad\Longleftrightarrow\quad E(q,t)\leq E(p,t).$$

On the left $q$ simulates $p$; on the right $\leq$ is coinductive structural subtyping in the translated signature.

## Depends on

- [Record encoding with an empty terminal record](record-encoding.md)
- [Simulation between BPA process words](process-simulation.md)
- [Coinductive structural subtyping](structural-subtyping.md)

## Proof depends on

- [One step of a label-indexed BPA process](process-step.md)
- [Continuation translation of concatenated BPA words](word-translation-concatenation.md)
- [The empty terminal record is above every encoded process](empty-record-upper-bound.md)
- [Only the empty word encodes a supertype of the empty terminal record](empty-record-lower-test.md)

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, Theorem 2.1 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
- [Appendix A of the extended version](https://arxiv.org/pdf/2307.13661v2#page=32), proof of Theorem 2.1.
