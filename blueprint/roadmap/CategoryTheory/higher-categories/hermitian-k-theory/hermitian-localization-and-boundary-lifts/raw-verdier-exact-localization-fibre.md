# The fiber of exact localization comes from the kernel

Let $p\colon\mathcal D\to\mathcal E$ be a raw Verdier projection of small
stable ∞-categories, $i\colon\mathcal K=\ker p\hookrightarrow\mathcal D$ its
kernel inclusion, and $F\colon\mathcal D\to\mathcal A$ exact with $\mathcal A$
a cocomplete stable ∞-category. There is a natural fiber sequence of exact
functors

$$
 i_!i^*F\longrightarrow F\longrightarrow p^*p_!F,
$$

whose maps are the restriction–extension counit and unit, respectively;
the exclamation mark means left Kan extension along the indicated
covariant functor. At $y$ the left term is
$\operatorname{colim}_{(k\to y)\in\mathcal K_{/y}}F(k)$, with its map to
$F(y)$ induced by the arrows $k\to y$.

## Proof sketch

At each $k\to y$, exactness identifies the fiber of
$F(y)\to F(\operatorname{cof}(k\to y))$ with $F(k)$. The indexing
∞-category is filtered and has contractible realization. Commuting its
colimit with finite limits and using the quotient Kan formula identifies
the fiber of the unit with $i_!i^*F$ via the counit. Left Kan extension
along the exact projection preserves exactness here, so both the right
term and this pointwise fiber are exact.

## Depends on

- [Strict Verdier sequences of small stable categories](../../algebraic-k-theory/stable-categorical-k-theory/categorical-k-invariants/strict-verdier-sequence.md)
- [Pointwise left Kan extension](../../../adjunctions-and-kan-extensions/infinity-kan-extensions/pointwise-left-kan-extension.md)
- [Exact functors between stable ∞-categories](../../stable-infinity-categories/exact-functor-characterization.md)

## Proof depends on

- [Kan extension by raw Verdier fractions](raw-verdier-fraction-kan-formulas.md)

## Expansion

1. Prove exactness of the Kan extension in the cocomplete stable target and identify the natural fiber map with the kernel counit, not just its object values.

## Sources

- Calmès et al., *Hermitian K-theory for stable ∞-categories II: Cobordism categories and additivity*, Acta Mathematica 235 (2025), 149–400, [DOI 10.4310/acta.2025.n235.n2.a1](https://doi.org/10.4310/acta.2025.n235.n2.a1). Numbered results and pages refer to the [author edition v5](https://arxiv.org/abs/2009.07224v5). Corollary A.1.7, implication (i) ⇒ (iv) and the proof (p. 118).
