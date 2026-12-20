# Only the empty word encodes a supertype of the empty terminal record

In the empty-terminal record encoding, put $t\triangleq\mathsf N\{\}$. For any process word $p$ of the given label-indexed BPA presentation, $t\leq E(p,t)$ implies $p=\varepsilon$. Each variable has a nonempty set of action alternatives.

## Depends on

- [Record encoding with an empty terminal record](record-encoding.md)
- [Coinductive structural subtyping](structural-subtyping.md)

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, second key property of the terminal type following Theorem 2.1 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
