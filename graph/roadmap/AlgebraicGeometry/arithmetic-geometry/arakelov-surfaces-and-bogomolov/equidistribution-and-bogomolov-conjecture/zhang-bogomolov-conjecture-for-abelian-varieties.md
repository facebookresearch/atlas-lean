# Zhang's theorem: the Bogomolov conjecture for abelian varieties

For any abelian variety $A$ over a number field $K$ equipped with the canonical Néron–Tate height $\hat{h}$ of a symmetric ample line bundle, an irreducible closed subvariety $Y \subseteq A_{\overline{K}}$ has essential minimum $\mu^{\mathrm{ess}}_{\hat{h}}(Y) = 0$ if and only if $Y$ is a torsion translate of an abelian subvariety of $A_{\overline{K}}$.

**Theorem (Zhang, 1998, Corollary 3 — Generalized Bogomolov conjecture for abelian varieties).** Let $K$ be a number field, let $A$ be an abelian variety over $K$, and let $\hat{h} \colon A(\overline{K}) \to \mathbb{R}_{\ge 0}$ be the canonical Néron–Tate height associated to a symmetric ample line bundle $L$ on $A$. Let $Y \subseteq A_{\overline{K}}$ be an irreducible closed subvariety. Then the following two conditions are equivalent:

1. $Y$ is a **torsion subvariety**, i.e. $Y = x_0 + B$ for a torsion point $x_0 \in A(\overline{K})_{\mathrm{tors}}$ and an abelian subvariety $B \subseteq A_{\overline{K}}$;
2. the essential minimum of $Y$ vanishes: $\mu^{\mathrm{ess}}_{\hat{h}}(Y) = 0$.

Equivalently, if $Y$ is not a torsion translate of an abelian subvariety, then there exists $\varepsilon > 0$ such that $\{x \in Y(\overline{K}) : \hat{h}(x) \le \varepsilon\}$ is not Zariski-dense in $Y$.

## Expansion

Zhang's proof extends Ullmo's equidistribution argument from curves to arbitrary subvarieties of abelian varieties. Key sub-nodes include:

- reducing by quotienting out the stabilizer $\operatorname{Stab}_A(Y)^0$ to the case where $Y$ has trivial connected stabilizer;
- constructing the difference morphism $\alpha_m \colon Y^m \to A^{m-1}$, $(y_1, \dots, y_m) \mapsto (y_1 - y_2, y_2 - y_3, \dots, y_{m-1} - y_m)$, which is generically finite onto its image for sufficiently large $m$ (Zhang 1998, Lemma 3.1);
- comparing the equidistribution limit measure on $Y^m$ with the pullback of the measure on $\alpha_m(Y^m)$ along the non-flat/ramification diagonal locus to contradict $\mu^{\mathrm{ess}}_{\hat{h}}(Y) = 0$.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Quotient of an abelian variety by an abelian subvariety](../../../abelian-varieties/rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md), for abelian subvarieties and the quotient by the connected stabilizer
- [The Néron–Tate height of an abelian variety over a number field](../../../abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md)
- [Essential minimum and absolute minimum of a subvariety](../neron-tate-heights-and-faltings-theory/essential-minimum-of-a-subvariety.md)
- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- [Ullmo's theorem: the Bogomolov conjecture for curves](ullmo-bogomolov-conjecture-for-curves.md)
- [Zhang's theorem on successive minima](../neron-tate-heights-and-faltings-theory/zhang-theorem-on-successive-minima.md)

## Proof depends on

- [Points of order dividing n over a separably closed field](../../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/points-of-order-dividing-n-over-a-separably-closed-field.md), for the torsion count in the density argument
- [Reduced identity component of a closed subgroup of an abelian variety](../../../abelian-varieties/gaudron-r-mond-isogeny-estimate/complete-reducibility/reduced-identity-component-of-a-subgroup.md), for the stabilizer and the closure of the torsion subgroup
- [Multiplication by n is finite, flat and surjective](../../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/multiplication-by-n-is-finite-flat-and-surjective.md), for lifting torsion points from the quotient
- [A symmetric very ample line bundle on an abelian variety](../../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/symmetric-very-ample-line-bundle.md), for the choice of height on the quotient
- [The Néron–Tate height of an abelian variety over a number field](../../../abelian-varieties/abelian-arithmetic-heights/neron-tate-height.md), for the torsion criterion and the parallelogram law over finite extensions of $K$
- [Finite morphisms are the proper locally quasi-finite morphisms](../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/zariski-s-main-theorem/finite-iff-proper-and-locally-quasi-finite.md), for the restriction of the difference morphism over an open subset of its image
- [Generic sequences of small algebraic points](generic-sequence-of-small-points.md)
- [Equidistribution of small points at every place (Yuan)](equidistribution-of-small-points-at-every-place.md), for the archimedean limit with semipositive adelic metrics
- [Szpiro–Ullmo–Zhang arithmetic equidistribution theorem](szpiro-ullmo-zhang-equidistribution.md)
- [Zhang's theorem on successive minima](../neron-tate-heights-and-faltings-theory/zhang-theorem-on-successive-minima.md)

## Sources

- Shou-Wu Zhang, *Equidistribution of small points on abelian varieties*, Annals of Mathematics (2) 147 (1998), no. 1, 159–165, Corollary 3, p. 160, <https://doi.org/10.2307/120986>.
