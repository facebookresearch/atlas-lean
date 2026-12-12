# Record encoding with an empty terminal record

Given label-indexed BPA equations, assign a unary constructor $t_X$ to each process variable $X$ and a fresh nullary constructor $t$ to termination. Write $L_X$ for the actions at $X$ and $u_{X,a}$ for the continuation of its $a$-alternative. Using the word translation $E$, the record signature is

$$t\triangleq \mathsf N\{\},\qquad t_X[\alpha]\triangleq \mathsf N\{a:E(u_{X,a},\alpha)\}_{a\in L_X}.$$

Here $\mathsf N$ denotes a record. The type representing a process word $p$ is $E(p,t)$.

## Depends on

- [Continuation translation of a BPA word](word-translation.md)

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, encoding preceding Theorem 2.1 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
