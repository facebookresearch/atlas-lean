# Fpqc descent of affine and quasi-affine morphism properties

Being an affine morphism and being a quasi-affine morphism are both fpqc-local properties on the target for morphisms of schemes.

Let $f \colon X \to Y$ be a morphism of schemes, and let $\{g_i \colon Y_i \to Y\}_{i \in I}$ be an fpqc covering of $Y$. Write $f_i \colon Y_i \times_Y X \to Y_i$ for the base change of $f$ along $g_i$.

**Lemma.**

1. (**Fpqc descent of affineness**) The morphism $f$ is affine if and only if $f_i$ is affine for every $i \in I$.
2. (**Fpqc descent of quasi-affineness**) The morphism $f$ is quasi-affine if and only if $f_i$ is quasi-affine for every $i \in I$.

The proof reduces to a single faithfully flat morphism $g \colon \operatorname{Spec}(R') \to \operatorname{Spec}(R)$ of affine schemes. Since quasi-compactness and separatedness descend along fpqc coverings, $\mathcal{A} = f_* \mathcal{O}_X$ is a quasi-coherent $\mathcal{O}_Y$-algebra commuting with flat base change, and the canonical morphism $j \colon X \to \underline{\operatorname{Spec}}_Y(\mathcal{A})$ is an isomorphism (respectively, a quasi-compact open immersion) after base change along $g_i$, hence over $Y$ by fpqc descent of isomorphisms and quasi-compact open immersions.

## Depends on

- [Fpqc descent for quasi-coherent sheaves](fpqc-descent-for-quasi-coherent-sheaves.md)
- [Universal effective epimorphisms for fpqc coverings](fpqc-universal-effective-epimorphisms.md)

## Proof depends on

- [Fpqc descent for quasi-coherent sheaves](fpqc-descent-for-quasi-coherent-sheaves.md)
- [Universal effective epimorphisms for fpqc coverings](fpqc-universal-effective-epimorphisms.md)
- [Is Proper of is Proper pullback snd spec map](../../schemes-and-morphisms/flat-smooth-and-etale-morphisms/descent-of-properties-of-morphisms/is-proper-of-is-proper-pullback-snd-spec.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 02L5](https://stacks.math.columbia.edu/tag/02L5)) and Lemma ([Tag 02L7](https://stacks.math.columbia.edu/tag/02L7)).
- A. Grothendieck, *Revêtements étales et groupe fondamental (SGA 1)*, Lecture Notes in Math. 224, Springer, 1971, Exposé VIII, Proposition 5.6.
