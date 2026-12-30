# Faltings's finiteness theorem for abelian varieties of bounded height

For any number field $K$, integer $g \ge 1$, and real bound $B$, there exist only finitely many $K$-isomorphism classes of $g$-dimensional principally polarized abelian varieties over $K$ with semistable reduction everywhere whose stable Faltings height satisfies $h_F(A) \le B$.

**Theorem (Faltings, 1983, Satz 1 — Northcott property for the Faltings height).** Let $K$ be a number field, let $g \ge 1$ be an integer, and let $B \in \mathbb{R}$. Then the set of $K$-isomorphism classes of principally polarized abelian varieties $(A, \lambda)$ of dimension $g$ over $K$ having **semistable reduction at every finite place** of $K$ and stable Faltings height

$$
h_F(A) \le B
$$

is finite. Combined with Faltings's isogeny height argument (showing the heights in an isogeny class take only finitely many values), every $K$-isogeny class of abelian varieties over $K$ contains only finitely many $K$-isomorphism classes (Faltings 1983, §5); together with Faltings's isogeny theorem, Hermite–Minkowski, and the Faltings–Serre method, this yields the Shafarevich conjecture (Faltings 1983, §5–§6).

## Depends on

- [Stable Faltings height](../../../abelian-varieties/stable-faltings-height/faltings-height.md)
- [Polarization](../../../abelian-varieties/rigidity-line-bundles-and-duality/polarization.md), for principal polarizations
- [Semistable reduction theorem for abelian varieties](../../../abelian-varieties/semistable-reduction-theorem.md), for semistable reduction
- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties

## Proof depends on

- [Pazuki's comparison of the theta height and the Faltings height](../../../abelian-varieties/theta-height/pazuki-height-comparison.md)
- [The stable Faltings height is invariant under finite extension](../../../abelian-varieties/stable-faltings-height/faltings-height-field-base-change.md)
- [Theta height](../../../abelian-varieties/theta-height/theta-height.md)
- [Good choice of isomorphisms](../../../abelian-varieties/theta-height/theta-embeddings/good-choice-of-isomorphisms.md), whose data are chosen over $\overline{\mathbb{Q}}$ and conjugated
- [Existence and uniqueness of good choices](../../../abelian-varieties/theta-height/theta-embeddings/existence-of-good-choices.md)
- [Theta embedding of level r](../../../abelian-varieties/theta-height/theta-embeddings/theta-embedding.md)
- [The theta embedding is determined up to a finite group](../../../abelian-varieties/theta-height/theta-embeddings/ambiguity-of-the-theta-embedding.md), for the finitely many conjugates of the image of the origin
- [Northcott's theorem for points of bounded degree](../../../../NumberTheory/heights-mahler-measure/northcott-for-points-of-bounded-degree.md)
- [Theta Nullwerte of the theta embedding](../../../abelian-varieties/theta-height/theta-embeddings/theta-nullwerte.md)
- [Theta constants of level r determine the period matrix up to the symplectic group](../../../abelian-varieties/theta-height/theta-embeddings/theta-constants-determine-the-period-matrix.md)
- [Period matrices of principally polarized complex abelian varieties](../../../abelian-varieties/theta-height/period-matrices.md)
- [Dual abelian variety](../../../abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $\operatorname{Pic}^0$ and dual homomorphisms, in the choice of a symmetric line bundle that defines the polarization
- [Line bundles on abelian varieties](../../../abelian-varieties/rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for the classes in $\operatorname{Pic}^0$ as differences of translates of an ample line bundle
- [Multiplication by n is finite, flat and surjective](../../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/multiplication-by-n-is-finite-flat-and-surjective.md), for the divisibility of $\operatorname{Pic}^0$
- [The kernel of multiplication by n is finite](../../../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/kernel-of-multiplication-by-n-is-finite.md), for the torsion points, which are algebraic
- [The exponential and the lattice of periods of a complex abelian variety](../../../abelian-varieties/gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md), for the density of the torsion points
- [Semistable forms of a polarized abelian variety are finite in number](../../../abelian-varieties/semistable-forms-of-a-polarized-abelian-variety.md)

## Expansion

The proof given with this page follows the pages under Proof depends on. Three of its steps have no page yet, and a good expansion states them:

- over an algebraically closed field of characteristic zero, every principal polarization is $\varphi_L$ for a symmetric ample line bundle $L$;
- for a principally polarized abelian variety over $K$, the conjugates over $K$ of the image of the origin under a theta embedding over $\overline{\mathbb{Q}}$ lie in one orbit of the finite group of the theta embeddings;
- an isomorphism over $\mathbb{C}$ between two abelian varieties over $\overline{\mathbb{Q}}$ is defined over $\overline{\mathbb{Q}}$.

It also compares the statement with Satz 1 of Faltings's article, whose proof goes through the moduli space of abelian varieties instead.

## Sources

- Gerd Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones Mathematicae 73 (1983), no. 3, 349–366, Satz 1 and Satz 6, <https://doi.org/10.1007/BF01388432>.
- Gerd Faltings and Gisbert Wüstholz (eds.), *Rational Points*, 3rd ed., Aspects of Mathematics E6, Vieweg, 1992, Chapters II–IV, <https://doi.org/10.1007/978-3-322-80340-5>.
- The proof through the theta height, by the pages linked above, is derived here.
