# Context conversion for reduction and algorithmic equality in λΠUN

If $\vdash \Gamma = \Delta$ in λΠUN, every judgement $\Gamma \vdash J$ of the following forms yields $\Delta \vdash J$ without changing the expressions in $J$:

- typed weak head reduction of types or terms, in one step or in its reflexive transitive closure;
- algorithmic comparison of neutrals, types or terms, with and without hats in all three cases.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md)
- [Algorithmic conversion for λΠUN](algorithmic-conversion-for-lambda-pi-u-n.md)

## Proof depends on

- [Context conversion for typing in λΠUN](context-conversion-for-typing.md)

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §2.2, Figure 4 (p. 23:7) and §4.1, Figure 6 (p. 23:24) for the judgements, and §4.2, Lemma 4.2 and its proof (p. 23:23) for their transport.
- The authors’ accompanying Agda development, [`Definition.Conversion.Stability`](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Conversion.Stability.html), `stabilityRedTerm` through `stabilityConv↓Term` for the reduction and comparison cases.
