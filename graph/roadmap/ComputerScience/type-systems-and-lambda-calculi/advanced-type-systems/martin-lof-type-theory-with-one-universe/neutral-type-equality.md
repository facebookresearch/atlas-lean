# Neutral type equality for λΠUN

Let $n$ be a neutral expression of λΠUN. If both $\Gamma \vdash n : A$ and $\Gamma \vdash n : B$ hold in the same context $\Gamma$, then $\Gamma \vdash A = B$.

## Depends on

- [The type theory λΠUN](the-type-theory-lambda-pi-u-n.md)

## Proof depends on

- [Π-injectivity and syntactic validity for λΠUN](pi-injectivity-and-syntactic-validity-for-lambda-pi-u-n.md)
- [Substitution in declarative judgements for λΠUN](substitution-for-declarative-judgements.md)

## Sources

- A. Abel, J. Öhman and A. Vezzosi, [*Decidability of Conversion for Type Theory in Type Theory*](https://www.cse.chalmers.se/~abela/popl18.pdf), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 23 (2018), [doi:10.1145/3158111](https://doi.org/10.1145/3158111), author-hosted final version, §2.1, Figure 1 (p. 23:4) for neutrality, and §3.6, Theorem 3.33 and its proof (p. 23:22).
- The authors’ accompanying Agda development, [`Definition.Typed.Consequences.NeTypeEq`](https://mr-ohman.github.io/logrel-mltt/decofconv/Definition.Typed.Consequences.NeTypeEq.html), `neTypeEq`.
