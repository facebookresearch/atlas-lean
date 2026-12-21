# Regular arithmetic surface

A regular arithmetic surface over the ring of integers $\mathcal{O}_K$ of a number field $K$ is an integral, regular, projective, flat $\mathcal{O}_K$-scheme $\pi \colon \mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ of relative dimension $1$ whose generic fiber $X_K$ is a smooth geometrically connected projective curve over $K$.

**Definition (Regular arithmetic surface and prime divisors).** Let $K$ be a number field with ring of integers $\mathcal{O}_K$. A **regular arithmetic surface** over $\mathcal{O}_K$ is a scheme $\mathcal{X}$ together with a morphism $\pi \colon \mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ such that:

1. $\mathcal{X}$ is integral, regular, and of Krull dimension $2$;
2. $\pi$ is projective and flat of relative dimension $1$;
3. the generic fiber $X_K = \mathcal{X} \times_{\mathcal{O}_K} K$ is a smooth, projective, geometrically connected curve over $K$ of genus $g \ge 0$.

Every prime Weil divisor $D$ on $\mathcal{X}$ (an integral closed subscheme of codimension $1$) falls into exactly one of two types:

- **horizontal:** $\pi|_D \colon D \to \operatorname{Spec}\mathcal{O}_K$ is finite and flat, so $D$ is the Zariski closure of a unique closed point of $X_K$;
- **vertical (fibral):** $\pi(D) = \{\mathfrak{p}\}$ for a unique maximal ideal $\mathfrak{p} \subset \mathcal{O}_K$, so $D$ is an irreducible component of the special fiber $\mathcal{X}_{\mathfrak{p}} = \mathcal{X} \times_{\mathcal{O}_K} \kappa(\mathfrak{p})$.

When $g \ge 1$, every smooth projective curve $X_K/K$ admits a unique minimal regular model $\mathcal{X} \to \operatorname{Spec}\mathcal{O}_K$ (containing no $(-1)$-curves in its special fibers), by Abhyankar–Lipman resolution and Lichtenbaum–Shafarevich minimal model theory.

## Depends on

- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)
- [The ring of integers of a number field is a Dedekind domain](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)

## Proof depends on

- [Arithmetic varieties and hermitian vector bundles](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-variety.md)

## Sources

- Suren Ju. Arakelov, *Intersection theory of divisors on an arithmetic surface*, Izvestiya Akademii Nauk SSSR, Seriya Matematicheskaya 38 (1974), no. 6, 1179–1192 (English transl.: Math. USSR Izvestiya 8 (1974), 1167–1180), §1, <https://doi.org/10.1070/IM1974v008n06ABEH002141>.
- Serge Lang, *Introduction to Arakelov Theory*, Springer, 1988, Chapter III, §1, <https://doi.org/10.1007/978-1-4612-1031-3>.
- Qing Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford Graduate Texts in Mathematics 6, Oxford University Press, 2002, Chapter 9, §9.3, Theorem 9.3.21, <https://global.oup.com/academic/product/algebraic-geometry-and-arithmetic-curves-9780199202492>.
