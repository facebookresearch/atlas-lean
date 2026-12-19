# Change of comparison type in algorithmic conversion for λΠUN

Let $\vdash \Gamma = \Delta$ be an equality of λΠUN contexts and let $\Gamma \vdash A = B$. If $\Gamma \vdash t\,\hat\Leftrightarrow\,u : A$, then $\Delta \vdash t\,\hat\Leftrightarrow\,u : B$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Algorithmic conversion for λΠUN](algorithmic-conversion-for-lambda-pi-u-n.md)

## Proof depends on

- [Π-injectivity and syntactic validity for λΠUN](pi-injectivity-and-syntactic-validity-for-lambda-pi-u-n.md)
- [Weak head normalization for λΠUN](weak-head-normalization-for-lambda-pi-u-n.md)
- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md): reduction implies judgemental equality.
- [Syntactic equality of type heads for λΠUN](syntactic-equality-of-weak-head-forms.md)
- [Context conversion for typing in λΠUN](context-conversion-for-typing.md)
- [Context conversion for reduction and algorithmic equality in λΠUN](context-conversion-for-reduction-and-comparison.md)

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §4.2, context equality (p. 23:23) and Lemma 4.4 with its proof (p. 23:24).
- The authors’ accompanying Agda development, [`Definition.Conversion.Conversion`](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Conversion.Conversion.html), `convConv↑Term` and `convConv↓Term`, including the use of Theorem 3.29 for weak head forms.
