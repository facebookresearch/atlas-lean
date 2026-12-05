# The full shifted Schlichting spectrum comparison

Let $E$ be a $\mathbb Z[1/2]$-linear exact category with duality $D$. Write $W=\mathrm{qIso}$ for its exact-category quasi-isomorphisms, $D_b$ for the duality on bounded complexes $\operatorname{Ch}^b(E)$, and $D^b(E)=\operatorname{Ch}^b(E)[W^{-1}]$. For each $n\ge 0$, localization gives an equivalence
$$\big|\operatorname{Poi}((S^e)^{(n)}(\operatorname{Ch}^b(E),W,D_b[n]))\big|\longrightarrow\big|\operatorname{Poi}((S^e)^{(n)}(D^b(E),Q_D^s[n]))\big|.$$
Here $S^e$ is the edgewise subdivided $S$-construction, $Q_D^s$ is the symmetric Poincaré structure of the localized duality, and $[n]$ denotes the indicated shift of duality or form structure. The edgewise $S/Q$ identification on the target makes these maps commute with the bonding maps induced by the vertex functors in the next edgewise $S$ direction.

## Proof sketch

Bounded complexes with $W$ are homotopically sound by Example B.2.1. Apply Lemma B.2.5 successively to identify each iterated stage's localization at pointwise weak equivalences. Apply Proposition B.2.6 to its shifted duality; Proposition B.1.2 and Remark B.1.1 identify the resulting edgewise stages and vertex maps with the hermitian $Q$-stages and maps.

## Depends on

- [Schlichting’s symmetric Grothendieck–Witt spectrum](schlichting-symmetric-gw-spectrum-construction.md)
- [Homotopical soundness of bounded exact complexes](bounded-exact-complexes-homotopical-soundness.md)
- [Symmetric structure from a symmetric bilinear functor](../quadratic-structures/symmetric-structure-from-bilinear-fixed-points.md)

## Proof depends on

- [Localization of homotopically sound S stages](sound-exact-s-construction-localization.md)
- [Poincaré forms localize when two is invertible](inverse-two-poincare-localization-comparison.md)

## Expansion

1. Iterate soundness and pointwise localization from Lemma B.2.5; in each shifted stage use Proposition B.2.6 on the form space. Track the vertex inclusion and shift through the edgewise identification. Compare the vertex-bonded prespectrum with the symmetric dg model by identifying those maps with the unit lift and cup products of equations (5.7)–(5.8).

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proposition B.1.2, Remark B.1.1 and the Appendix B.2 comparison after Corollary B.2.3 and proof of Corollary B.2.4, pp. 144–146.
