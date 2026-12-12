# The empty terminal record is above every encoded process

In the empty-terminal record encoding of any label-indexed BPA presentation, let $t\triangleq\mathsf N\{\}$. For every process word $q$, including $\varepsilon$, its encoding satisfies $E(q,t)\leq t$ in structural subtyping.

## Depends on

- [Record encoding with an empty terminal record](record-encoding.md)
- [Coinductive structural subtyping](structural-subtyping.md)

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, first key property of the terminal type following Theorem 2.1 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
