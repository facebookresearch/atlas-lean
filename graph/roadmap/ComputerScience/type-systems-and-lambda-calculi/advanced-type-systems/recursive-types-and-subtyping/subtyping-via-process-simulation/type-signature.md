# Recursive type signatures in alternating normal form

A normalized signature is a finite family of equations $t[\alpha_1,\ldots,\alpha_n] \triangleq A$, one for each defined constructor $t$ of arity $n$ (possibly zero). The structural type $A$ is closed except for the listed parameters. Constructors, including $t$ itself, may occur in $A$.

Named types are constructor applications $t[\theta]$, parameters $\alpha$, or quantified variables $x$. The substitution $\theta$ assigns one named type to each parameter of $t$. Structural types are built in one layer: a product or function of two named types, the unit type, a record or variant with named field types indexed by a finite set of distinct labels (possibly empty), or $\forall x.\tau$ or $\exists x.\tau$ with named body $\tau$. Thus the immediate components of a structural type are named, while each constructor has a structural body.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §§2.1.1–2.1.3 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
