# Universe membership for λΠUN

In [λΠUN](the-type-theory-lambda-pi-u-n.md), a well-formed type in which the universe $\mathsf{U}$ does not occur is an element of $\mathsf{U}$, and the same holds for equality of such types:

1. if $\Gamma \vdash A$ and the expression $A$ has no subexpression $\mathsf{U}$, then $\Gamma \vdash A : \mathsf{U}$;
2. if $\Gamma \vdash A = B$ and neither $A$ nor $B$ has a subexpression $\mathsf{U}$, then $\Gamma \vdash A = B : \mathsf{U}$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)

## Proof depends on

- [Π-injectivity and syntactic validity for λΠUN](pi-injectivity-and-syntactic-validity-for-lambda-pi-u-n.md)

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §3.6, Theorem 3.34 and its proof by induction on the judgements using syntactic validity, Theorem 3.26 (p. 23:22).
