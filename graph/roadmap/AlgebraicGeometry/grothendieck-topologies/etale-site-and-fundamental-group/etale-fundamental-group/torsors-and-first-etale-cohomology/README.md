# Torsors under a finite abelian group and first étale cohomology

Let $X$ be a scheme and $M$ a finite abelian group, also written $M$ for the constant sheaf it
defines on the small étale site $X_{\mathrm{et}}$. An $M$-torsor on $X_{\mathrm{et}}$ is represented
by a finite étale covering $P \to X$ with a right action of $M$ over $X$ that is simply transitive
on the geometric fibres, a Galois covering of $X$ with group $M$, and every such covering represents
one. Taking the class of a torsor is a bijection from the isomorphism classes of $M$-torsors onto
$H^1(X_{\mathrm{et}}, M)$, compatible with inverse images along morphisms of schemes and with change
of group along homomorphisms $M \to M'$. These statements hold for any scheme $X$, and give the
torsor description used in
[The étale fundamental group and first étale cohomology with finite coefficients](../etale-fundamental-group-and-first-cohomology.md),
its item 2. Torsors under a non-abelian finite group are not treated in this folder.

The pages start with [torsors under a sheaf of modules](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/README.md) on a site, morphisms of torsors and trivial
torsors, and the class of a torsor, defined through the extension of the constant sheaf it
determines; then the bijection with first cohomology and the Čech description. On the small étale
site come subcanonicity, the constant sheaf as the sheaf of locally constant functions, the torsor
of a Galois covering and, conversely, the Galois covering representing a torsor. The last pages
concern inverse images and change of group.

- [The extension attached to a torsor](extension-attached-to-a-torsor.md)
- [The class of a torsor](class-of-a-torsor.md)
- [Torsors and first cohomology](torsors-and-first-cohomology.md)
- [Torsors trivialized by a covering and Čech cohomology](torsors-trivialized-by-a-covering.md)
- [The small étale site is subcanonical](small-etale-site-is-subcanonical.md)
- [The constant sheaf on the small étale site](constant-sheaf-on-the-small-etale-site.md)
- [The torsor of a Galois covering](torsor-of-a-galois-covering.md)
- [Descent data and sheaves whose restrictions are representable](descent-data-and-sheaves-with-representable-restrictions.md)
- [Finite locally constant sheaves are represented by finite étale coverings](finite-locally-constant-sheaves-are-representable.md)
- [Torsors under a finite group are represented by Galois coverings](torsors-are-represented-by-galois-coverings.md)
- [Sheafified left Kan extension is left adjoint to restriction](sheafified-left-kan-extension-adjunction.md)
- [The exact inverse image on small étale sites](exact-inverse-image-on-small-etale-sites.md)
- [Inverse image of a representable étale sheaf](inverse-image-of-representable-etale-sheaves.md)
- [Disjoint constant families under étale base change](disjoint-constant-families-under-etale-base-change.md)
- [Adjoint formula for inverse image of a constant module](adjoint-formula-for-inverse-image-of-a-constant-module.md)
- [Exact functors preserve Yoneda products](exact-functors-preserve-yoneda-products.md)
- [Pullback of étale cohomology along a morphism of schemes](pullback-of-etale-cohomology.md)
- [Inverse image of torsor classes](inverse-image-of-torsor-classes.md)
- [The contracted product of a torsor along a homomorphism](contracted-product-of-a-torsor.md)
- [Change of group for torsor classes](change-of-group-for-torsor-classes.md)

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Section 21.4 (Tag 03AG), first cohomology and torsors, with Definition 21.4.1 (Tag 03AH), Lemma
  21.4.2 (Tag 03AI) and Lemma 21.4.3 (Tag 03AJ); Lemma 21.10.4 (Tag 0A6G); Lemma 59.64.4 (Tag
  03RV); Lemma 59.85.1 (Tag 0A5G) and its proof.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given: Exposé XI,
  §4, pp. 225–228 (principal bundles over any base scheme, Définition 4.1, Proposition 4.2,
  Corollaire 4.3, the associated bundles and Définition 4.4), and §5, pp. 230–231 (over a connected
  base, principal bundles under a finite constant group are principal coverings).
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013), <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: Proposition 10.6, p. 73; §11, the definition of
  principal homogeneous spaces, p. 76, Proposition 11.1, p. 77, Remark 11.2 and Example 11.3, p. 78.
