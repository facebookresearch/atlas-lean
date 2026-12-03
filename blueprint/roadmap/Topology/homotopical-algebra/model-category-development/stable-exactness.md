# Stable exactness and long exact sequences

In a pointed model category whose ordinary suspension and loop functors are inverse equivalences on the homotopy category, construct natural homotopy fiber and cofiber triangles, signed connecting maps and represented long exact sequences. Homotopy pushout and pullback squares coincide, and finite homotopy products and coproducts form biproducts. Derived Quillen adjoints preserve the corresponding homotopy constructions and are exact.

## Depends on

- [Stable models for general T-spectra](stable-spectrum-models.md)
- [Weak preservation, replacement choices and accessibility](functorial-replacements.md)
- [Derived mapping objects and stable invariants](derived-mappings.md)
- [Diagram model structures and realization](diagram-models-realization.md)

## Expansion

- **4.1** Provide functorial homotopy fibers, cofibers, homotopy limits and homotopy colimits. Construct the ordinary suspension–loop adjunction and its derived equivalence under ordinary stability.

- **4.2** Construct distinguished fiber and cofiber triangles, Puppe sequences, connecting maps and represented long exact sequences, naturally on maps of diagrams and with specified signs.

- **4.3** Prove that homotopy pushout squares are homotopy pullback squares and conversely, and that finite homotopy products and coproducts of the same family agree as biproducts.

- **4.4** Give preservation criteria for derived functors, including exactness of derived Quillen adjoints between stable model categories.

## Source-specific criteria

### Pointed homotopy constructions and the circle action

Let C be a pointed model category with functorial factorizations. For a direct indexing category, use its direct diagram model to define the homotopy colimit by cofibrant diagram replacement followed by colimit. For an inverse indexing category, use fibrant diagram replacement followed by limit. These diagram models and Quillen adjunctions exist for every model category by Hovey Theorem 5.1.3 and Corollary 5.1.6. In particular, the span and cospan shapes give homotopy pushouts and pullbacks; inserting the same zero object gives homotopy cofibers and fibers.

For a different small indexing category, specify the diagram model and the colimit–constant or constant–limit Quillen adjunction being used. A projective model has pointwise weak equivalences and fibrations; an injective model has pointwise weak equivalences and cofibrations. Projective models exist for cofibrantly generated coefficients, and injective models for combinatorial coefficients. A general Reedy model does not by itself assert that unweighted colimit or limit is Quillen: retain the required constant-weight condition. Riehl Theorem 11.5.1, Corollary 11.5.3 and Theorem 14.3.1 give the compatible simplicial weighted constructions and replacement formulas. Their weighted universal properties also give the derived mapping-space descriptions of homotopy limits and colimits under the indicated cofibrancy and fibrancy conditions.

The constructions are functorial on the category of diagrams and descend through pointwise weak equivalences. Retain the zero maps, replacement maps and cone or cocone comparison legs. Homotopy limits and colimits are derived diagram constructions; they need not be limits or colimits of the resulting diagram in Ho(C).

Hovey Definition 6.1.1 defines ordinary suspension and loops using the framing-derived pointed simplicial action:

\[
\Sigma X=X\wedge^{\mathbf L}S^1,
\qquad \Omega X=\mathbf R\operatorname{Hom}_*(S^1,X).
\]

They form an adjunction. Suspension can be computed as the cokernel of the two ends of a cylinder on QX; loops as the kernel of the two-end projection of a path object on RX. For cofibrant A and fibrant Y, Lemma 6.1.2 gives natural isomorphisms

\[
\pi_t\operatorname{Map}^h_*(A,Y)
\cong[\Sigma^t A,Y]\cong[A,\Omega^tY]
\qquad(t\geq0).
\]

With a compatible pointed simplicial model action, tensor and cotensor with the cofibrant circle give a point-set Quillen adjunction; a compatible topological action gives the corresponding based-circle adjunction. Identify its derived adjunction with the framing construction, retaining the units, counits and comparison maps. Hovey Theorem 5.6.2 and its pointed form, Theorem 5.7.3, give this compatibility. Ordinary stability means that this ordinary suspension–loop adjunction is an equivalence. Inversion of a separate spectrum coordinate T requires a comparison with ordinary suspension before it supplies this hypothesis.

### Natural stable triangles and signed connecting maps

Assume C is stable in the sense of Schwede–Shipley Definition 2.1.1: its ordinary suspension and loop functors on Ho(C) are inverse equivalences. Hovey Lemma 7.1.2 makes Ho(C) additive, and Proposition 7.1.6 makes its cofiber sequences into distinguished triangles. Schwede–Shipley §2.1 states this conclusion and the agreement, up to sign, of fiber and cofiber sequences.

Use functorial replacements on actual arrow diagrams to construct these triangles and their connecting maps. They are natural for maps of those diagrams and their pointwise weak-equivalence localizations. A square specified only in Ho(C) admits a third triangle map by Hovey Proposition 6.3.5; that extension is generally nonunique and is not a functorial cone construction on arbitrary Ho(C) arrows.

Fix Hovey's right-coaction convention for the cofiber boundary. The distinguished triangle

\[
A\xrightarrow{f}B\xrightarrow{g}C\xrightarrow{\partial}\Sigma A
\]

rotates to

\[
B\xrightarrow{g}C\xrightarrow{\partial}\Sigma A
\xrightarrow{-\Sigma f}\Sigma B.
\]

The inverse in the suspension cogroup gives this sign in Proposition 6.3.4 and Definition 7.1.5(d). Write \(\eta:X\to\Omega\Sigma X\) and \(\epsilon:\Sigma\Omega X\to X\) for the same suspension–loop unit and counit. With Hovey's fiber convention, \(\Omega Z\to X\to Y\xrightarrow{h}Z\) is a fiber sequence exactly when

\[
\Omega Z\longrightarrow X\longrightarrow Y
\xrightarrow{-\epsilon_Z^{-1}\circ h}\Sigma\Omega Z
\]

is a cofiber sequence, by Theorem 7.1.11. Keep these sign and adjunction comparisons when changing a cone or fiber model.

For every representing object P and every integer n, set \(\pi_n^P(X)=[\Sigma^nP,X]\). Lemma 7.1.10, its dual, and repeated signed rotation give natural long exact sequences, including

\[
\cdots\longrightarrow\pi_n^P(A)\longrightarrow\pi_n^P(B)
\longrightarrow\pi_n^P(C)\xrightarrow{\partial_*}\pi_{n-1}^P(A)
\longrightarrow\cdots.
\]

The connecting map is induced by the same boundary, followed by the suspension–loop identification. No generator or compactness condition on P is needed for represented exactness. Retain naturality both in the diagram and in P; generator detection is a separate criterion.

### Finite stable square and biproduct comparisons

For the same square in a stable model category, the comparison from its homotopy pushout is a weak equivalence if and only if the comparison to its homotopy pullback is a weak equivalence. One way to derive this is to replace the square by cofibrant or fibrant diagrams, compare the homotopy cofibers or fibers of its parallel arrows, and use the fiber–cofiber identification of Hovey Theorem 7.1.11. The represented exact sequences of Lemma 7.1.10 detect the comparison isomorphisms. The gluing step uses the model-category cube lemma, Hovey Lemma 5.2.6. This argument keeps the given square and its derived comparison maps, rather than choosing an unrelated triangle with the same objects.

For a finite family \((X_i)\), the canonical map from its homotopy coproduct to its homotopy product is an isomorphism. Its inclusion–projection entries are the identity for equal indices and zero otherwise, and the comparison is natural in all family maps. Hovey Example 1.3.11 identifies derived products and coproducts with products and coproducts in Ho(C); Lemma 7.1.2 gives the finite biproduct comparison. The empty family gives the same zero object. These statements concern bicartesian squares and the same finite family, not equality of limits and colimits of arbitrary unrelated finite diagrams.

### Exact derived Quillen functors

Let \(F\dashv U:C\rightleftarrows D\) be a Quillen adjunction between pointed model categories. Its full derived adjunction \(\mathbf LF\dashv\mathbf RU\), including the derived units and counits, is given by Hovey Lemma 1.3.10. Proposition 6.4.1 shows that \(\mathbf LF\) preserves cofiber sequences with the natural suspension comparison, while \(\mathbf RU\) preserves fiber sequences with its loop comparison. The comparison uses the original adjunction and framing maps, and preserves the coaction or action that defines the connecting map.

When C and D are ordinarily stable, both derived functors are exact for their distinguished triangles. Use the signed fiber–cofiber identification of Theorem 7.1.11; Proposition 7.1.12 gives the corresponding exact-adjunction criterion for the derived closed pointed-simplicial action. Retain the suspension and loop comparisons as mates, with the original units and counits.

For homotopy colimits or limits, also use the relevant diagram models: pointwise F must be left Quillen and colimit left Quillen, or pointwise U right Quillen and limit right Quillen. Ordinary preservation of colimits or limits and Hovey's derived compositor, Theorem 1.3.7 and its dual, then give natural preservation comparisons on whole diagrams. Under these hypotheses \(\mathbf LF\) preserves homotopy colimits and \(\mathbf RU\) preserves homotopy limits; ordinary stability supplies the finite fiber/cofiber consequences.

In a stable monoidal model category, fixing a cofibrant tensor parameter gives a Quillen tensor–internal-Hom adjunction by the pushout-product criterion. Its derived tensor is evaluated on cofibrant replacements, and its derived internal Hom on a cofibrant source and fibrant target, as in Hovey Proposition 4.3.1. Apply the preceding preservation and exactness results to those actual adjoints, with all parameter and diagram naturality maps.

## References

- Mark Hovey, *Model Categories*, Mathematical Surveys and Monographs 63, American Mathematical Society (1999): Theorem 1.3.7 and Lemma 1.3.10, printed pp.17–19 / PDF pp.27–29; Example 1.3.11, printed p.19 / PDF p.29. [AMS edition](https://doi.org/10.1090/surv/063).
- Hovey, Theorem 5.1.3 and Corollary 5.1.6, printed pp.120–123 / PDF pp.130–133; Lemma 5.2.6, printed pp.126–127 / PDF pp.136–137; Theorem 5.6.2 and Theorem 5.7.3, printed pp.136–137 and 145 / PDF pp.146–147 and 155. [Diagram and framing chapters](https://doi.org/10.1090/surv/063).
- Hovey, Definition 6.1.1 and Lemma 6.1.2, printed p.148 / PDF p.158; Definitions 6.2.6–6.2.7 and Propositions 6.3.4–6.3.5, printed pp.156–159 / PDF pp.166–169; Proposition 6.4.1, printed pp.163–164 / PDF pp.173–174. [Pointed constructions and their signs](https://doi.org/10.1090/surv/063).
- Hovey, Definition 7.1.1, Lemma 7.1.2, Definition 7.1.5 and Proposition 7.1.6, printed pp.176–178 / PDF pp.186–188; Lemma 7.1.10, Theorem 7.1.11 and Proposition 7.1.12, printed pp.180–182 / PDF pp.190–192. [Stable triangulated structure and exactness](https://doi.org/10.1090/surv/063).
- Stefan Schwede and Brooke Shipley, *Stable model categories are categories of modules*, *Topology* 42 (2003), 103–153, §2.1 and Definition 2.1.1, printed p.107 / PDF p.5. [Published article PDF](https://www.math.uni-bonn.de/people/schwede/stablemodelcats.pdf#page=5); [DOI](https://doi.org/10.1016/S0040-9383(02)00006-X).
- Emily Riehl, *Categorical Homotopy Theory*, New Mathematical Monographs 24, Cambridge University Press (2014), §7.7, printed p.92 / PDF p.108; Theorem 11.5.1, Corollary 11.5.3 and Remark 11.5.9, printed pp.144–147 / PDF pp.160–163; Theorem 14.3.1 and Remark 14.3.4, printed pp.194–195 / PDF pp.210–211. [Readable author PDF](https://emilyriehl.github.io/files/cathtpy.pdf#page=160).
- Hovey, Definition 4.2.1 and Proposition 4.3.1, printed pp.107 and 115–116 / PDF pp.117 and 125–126: the tensor–Hom Quillen criterion and its derived adjunction. [Monoidal chapter](https://doi.org/10.1090/surv/063).
