# Derivable judgements are reducible in λΠUN

Use the Kripke logical relation for λΠUN with judgemental equality for types, terms and neutral comparison.
For each derivation of $\Gamma\vdash J$ there is a level $\ell\in\{0,1\}$ with $\Gamma\Vdash_\ell J$, where $J$ ranges over

- a type $A$,
- a type equality $A=B$,
- a term judgement $t:A$,
- a term equality $t=u:A$.

The context $\Gamma$ need not be empty.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Generic equality for λΠUN](generic-equality.md)
- [Kripke reducibility for λΠUN](kripke-reducibility.md)

## Proof depends on

- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md): inclusion of reduction in judgemental equality for Instance 1.
- Judgemental equality satisfies the generic equality conditions (Instance 1).
- [The fundamental theorem of logical relations for λΠUN](fundamental-theorem-of-logical-relations.md)
- [Valid judgements are reducible in λΠUN](reducibility-of-valid-judgements.md)

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §3.1, Instance 1 (p. 23:12), §3.2 (the four judgements, p. 23:12) and §3.5, Corollary 3.22 and its proof (p. 23:21).
