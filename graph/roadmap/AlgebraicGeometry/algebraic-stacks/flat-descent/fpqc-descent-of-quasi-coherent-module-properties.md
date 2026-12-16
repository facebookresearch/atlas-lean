# Fpqc descent of finiteness and flatness of quasi-coherent sheaves

Being of finite type, of finite presentation, flat, or finite locally free is an fpqc-local property for quasi-coherent sheaves on a scheme.

Let $X$ be a scheme, let $\mathcal{F}$ be a quasi-coherent $\mathcal{O}_X$-module, and let $\{f_i \colon X_i \to X\}_{i \in I}$ be an fpqc covering.

**Lemma.** For each property $\mathcal{P}$ in the list

1. being of finite type,
2. being of finite presentation,
3. being flat as an $\mathcal{O}_X$-module, and
4. being finite locally free (locally on $X$ isomorphic to $\mathcal{O}_X^{\oplus r}$ for a locally constant finite rank $r$),

the quasi-coherent sheaf $\mathcal{F}$ has property $\mathcal{P}$ on $X$ if and only if the pullback $f_i^* \mathcal{F}$ has property $\mathcal{P}$ on $X_i$ for every $i \in I$.

In particular, finite locally free sheaves and invertible sheaves form full substacks of the fpqc stack of quasi-coherent sheaves.

## Depends on

- [Fpqc descent for quasi-coherent sheaves](fpqc-descent-for-quasi-coherent-sheaves.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-smooth-and-etale-morphisms/flat-morphism-of-schemes.md)

## Proof depends on

- [Fpqc descent for quasi-coherent sheaves](fpqc-descent-for-quasi-coherent-sheaves.md)
- [Faithfully flat descent for modules](faithfully-flat-descent-for-modules.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-smooth-and-etale-morphisms/flat-morphism-of-schemes.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemmas ([Tag 05AZ](https://stacks.math.columbia.edu/tag/05AZ), [Tag 05B0](https://stacks.math.columbia.edu/tag/05B0), [Tag 05B1](https://stacks.math.columbia.edu/tag/05B1), [Tag 05B2](https://stacks.math.columbia.edu/tag/05B2)).
