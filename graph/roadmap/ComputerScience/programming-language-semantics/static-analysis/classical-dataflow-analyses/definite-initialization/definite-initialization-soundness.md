# Soundness of definite initialization for IMP

Let $c,d$ be IMP commands, $s,t$ partial integer states and $A$ a set of variable
names. Assume the definite initialization judgment $D(\operatorname{dom}(s),c,A)$
holds and $(c,s)\to^*(d,t)$ by zero or more initialization-sensitive steps.
Then either $d=\mathtt{skip}$ or there are a command $e$ and a state $u$ with
$(d,t)\to(e,u)$.

## Depends on

- [Syntax and variable occurrences for definite initialization](initialization-sensitive-imp-syntax.md)
- [Arithmetic evaluation with uninitialized variables](arithmetic-evaluation-with-uninitialized-variables.md)
- [Small steps of IMP with uninitialized variables](initialization-sensitive-imp-steps.md)
- [Definite initialization of IMP commands](definite-initialization-judgment.md)

## Proof depends on

- [Arithmetic evaluation succeeds on initialized variables](initialized-arithmetic-evaluation.md)
- [Boolean evaluation succeeds on initialized variables](initialized-boolean-evaluation.md)
- [Definite initialization retains its input variables](definite-initialization-inclusion.md)

## Sources

- T. Nipkow and G. Klein, [*Concrete Semantics with Isabelle/HOL*](https://concrete-semantics.org/concrete-semantics.pdf), Springer, 2014; revised version of January 21, 2026, §10.1.3, Theorem 10.4, p. 151.
- T. Nipkow and G. Klein, [*Concrete Semantics*](https://concrete-semantics.org/imp.pdf), companion theories, 21 January 2026, §9.7, `D_sound`, p. 64.
