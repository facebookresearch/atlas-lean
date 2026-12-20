# Continuation translation of a BPA word

Fix a unary type-constructor name $t_X$ for each variable $X$ of a label-indexed BPA presentation. For a finite process word $p$ and a named type $\tau$, the named type $E(p,\tau)$ uses $\tau$ as the continuation after $p$. It is defined by recursion on the word:

$$E(\varepsilon,\tau)=\tau,\qquad E(Xq,\tau)=t_X[E(q,\tau)].$$

## Depends on

- [Label-indexed BPA equations](label-indexed-equations.md)
- [Recursive type signatures in alternating normal form](type-signature.md)

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, definition of the translation on process words ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
