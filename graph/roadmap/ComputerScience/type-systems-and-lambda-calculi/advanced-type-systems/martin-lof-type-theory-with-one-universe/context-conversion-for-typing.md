# Context conversion for typing in λΠUN

Suppose $\vdash \Gamma = \Delta$ in λΠUN. Then $\vdash \Gamma$, $\vdash \Delta$ and $\Delta \vdash \mathrm{id} : \Gamma$.
Moreover, $\Gamma \vdash J$ implies $\Delta \vdash J$ with the same expressions for each of the four forms of $J$: a type $A$, a type equality $A = B$, a typing $t : A$ or a term equality $t = u : A$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)

## Proof depends on

- [Substitution in declarative judgements for λΠUN](substitution-for-declarative-judgements.md)
- [Π-injectivity and syntactic validity for λΠUN](pi-injectivity-and-syntactic-validity-for-lambda-pi-u-n.md): syntactic validity of type equality.

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §2.2 (p. 23:9) for substitutions and §4.2, context equality and Lemma 4.1 (p. 23:23) for all conclusions.
- The authors’ accompanying Agda development, [`Definition.Conversion.Stability`](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Conversion.Stability.html), `contextConvSubst`, `stability`, `stabilityEq` and `stabilityTerm` for the identity substitution and the use of syntactic validity and substitution.
