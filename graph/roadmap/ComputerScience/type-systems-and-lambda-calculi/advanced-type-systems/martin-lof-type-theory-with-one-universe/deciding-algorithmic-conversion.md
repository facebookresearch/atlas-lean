# Decidability of algorithmic conversion for λΠUN

Fix equal contexts $\vdash \Gamma = \Delta$ in λΠUN. In each case the inputs include derivations comparing each expression with itself. A decision gives a derivation of the requested judgement (with a witness in the first case) or a refutation.

1. **Neutrals.** Given $\Gamma \vdash n\,\hat\leftrightarrow\,n : A$ and $\Delta \vdash m\,\hat\leftrightarrow\,m : B$, one can decide whether there is a type $C$ with $\Gamma \vdash n\,\hat\leftrightarrow\,m : C$.
2. **Types.** Given $\Gamma \vdash A\,\hat\Leftrightarrow\,A$ and $\Delta \vdash B\,\hat\Leftrightarrow\,B$, one can decide $\Gamma \vdash A\,\hat\Leftrightarrow\,B$.
3. **Terms.** Given $\Gamma \vdash t\,\hat\Leftrightarrow\,t : A$ and $\Delta \vdash u\,\hat\Leftrightarrow\,u : A$ at the same type $A$, one can decide $\Gamma \vdash t\,\hat\Leftrightarrow\,u : A$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)
- [Algorithmic conversion for λΠUN](algorithmic-conversion-for-lambda-pi-u-n.md)

## Proof depends on

- [Π-injectivity and syntactic validity for λΠUN](pi-injectivity-and-syntactic-validity-for-lambda-pi-u-n.md): including syntactic inequality.
- [Weak head normalization for λΠUN](weak-head-normalization-for-lambda-pi-u-n.md)
- [Syntactic equality of type heads for λΠUN](syntactic-equality-of-weak-head-forms.md)
- [Substitution in declarative judgements for λΠUN](substitution-for-declarative-judgements.md)
- [Neutral type equality for λΠUN](neutral-type-equality.md)
- [Typed weak head reduction in λΠUN](typed-weak-head-reduction-in-lambda-pi-u-n.md): determinism of reduction.
- [Context conversion for typing in λΠUN](context-conversion-for-typing.md)
- [Context conversion for reduction and algorithmic equality in λΠUN](context-conversion-for-reduction-and-comparison.md)
- [Soundness of algorithmic conversion for dependent type theory](../soundness-of-algorithmic-conversion-for.md): soundness for both relations on each of neutrals, types and terms (Lemma 4.3).
- [Change of comparison type in algorithmic conversion for λΠUN](changing-the-comparison-type.md)

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §4.2, context equality and Lemmas 4.1 to 4.4 (pp. 23:23 to 23:24), Theorem 4.5 and its proof (p. 23:25) for the three decisions and their prerequisites.
- The authors’ accompanying Agda development, [`Definition.Conversion.Decidable`](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Conversion.Decidable.html), `dec~↑`, `decConv↑` and `decConv↑Term` for the inputs and constructive decisions. See also [`Tools.Nullary`](https://mr-ohman.github.io/logrel-mltt/decofconv/Tools.Nullary.html), `Dec`.
