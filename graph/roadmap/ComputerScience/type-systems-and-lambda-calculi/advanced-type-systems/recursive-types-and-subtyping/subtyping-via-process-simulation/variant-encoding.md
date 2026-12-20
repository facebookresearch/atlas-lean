# Variant encoding of BPA alternatives

For label-indexed BPA equations, let $t$ be a fresh nullary constructor and $t_X$ a fresh unary constructor for each process variable $X$. Write $+$ for a variant, $L_X$ for the actions at $X$, $u_{X,a}$ for the continuation of its $a$-alternative, and $E$ for the word translation. The variant signature with an empty terminal variant is

$$t\triangleq +\{\},\qquad t_X[\alpha]\triangleq +\{a:E(u_{X,a},\alpha)\}_{a\in L_X}.$$

A process word $p$ is represented by $E(p,t)$.

## Depends on

- [Continuation translation of a BPA word](word-translation.md)

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, variant substitution after Corollary 2.4 applied to the encoding of Theorem 2.1 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
