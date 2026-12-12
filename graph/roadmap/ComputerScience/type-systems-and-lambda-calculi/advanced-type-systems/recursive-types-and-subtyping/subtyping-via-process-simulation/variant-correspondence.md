# Simulation is preserved by the variant encoding

Fix a finite label-indexed BPA presentation with nonempty action sets. Under the encoding by coinductively interpreted variants with terminal type $t\triangleq+\{\}$, the following holds for every pair of process words $p,q$:

$$p\preceq q\quad\Longleftrightarrow\quad E(p,t)\leq E(q,t).$$

Here $q$ simulates $p$ and $\leq$ is structural subtyping. The simulated process is on the left of the subtype judgment.

## Depends on

- [Variant encoding of BPA alternatives](variant-encoding.md)
- [Simulation between BPA process words](process-simulation.md)
- [Coinductive structural subtyping](structural-subtyping.md)

## Proof depends on

- [One step of a label-indexed BPA process](process-step.md)
- [Continuation translation of concatenated BPA words](word-translation-concatenation.md)

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, remark after Corollary 2.4, variant form of Theorem 2.1 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
