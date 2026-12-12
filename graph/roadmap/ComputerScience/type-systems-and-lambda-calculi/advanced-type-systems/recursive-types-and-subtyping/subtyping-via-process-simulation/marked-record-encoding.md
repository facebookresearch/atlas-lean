# Record encoding with a fresh end marker

Given label-indexed BPA equations, choose a label $e$ not used by any equation and a closed named type $t_0$. Use fresh names $t_X$ for the unary process constructors and $t$ for the nullary terminal constructor. With $E$ the word translation and $u_{X,a}$ the continuation at label $a\in L_X$, define

$$t\triangleq\mathsf N\{e:t_0\},\qquad t_X[\alpha]\triangleq\mathsf N\bigl(\{a:E(u_{X,a},\alpha)\}_{a\in L_X}\cup\{e:t_0\}\bigr).$$

The union combines fields of a single record. The type representing $p$ is $E(p,t)$. The choice $t_0\triangleq\mathsf N\{e:t_0\}$ uses only nonempty records.

## Depends on

- [Continuation translation of a BPA word](word-translation.md)

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.2, revised encoding before Theorem 2.3 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
