# Torsors under a finite group are represented by Galois coverings

Let $X$ be a scheme and $M$ a finite abelian group, regarded as the constant sheaf on the small étale
site $X_{\mathrm{et}}$. Every $M$-torsor $P$ on $X_{\mathrm{et}}$ is isomorphic to the torsor of a
Galois covering of $X$ with group $M$ whose underlying morphism $V \to X$ is finite étale: there are
a finite étale surjective $V \to X$ with a right action of $M$ over $X$ making it a Galois covering,
and an isomorphism of $M$-torsors from $U \mapsto \operatorname{Hom}_X(U, V)$ to $P$. Together with
[The torsor of a Galois covering](torsor-of-a-galois-covering.md), this identifies $M$-torsors on
$X_{\mathrm{et}}$ with Galois coverings of $X$ with group $M$, finite étale over $X$.

An $M$-torsor is locally isomorphic to the trivial torsor, the constant sheaf of the finite set $M$,
so it is finite locally constant; hence it is represented by a finite étale $V \to X$, and the
action of $M$ on the sheaf is an action on $V$ over $X$ by Yoneda.

## Depends on

- [The torsor of a Galois covering](torsor-of-a-galois-covering.md), for Galois coverings and their
  torsors
- [Sheaf Torsor](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/sheaf-torsor.md), for $M$-torsors
- [Hom](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/hom.md), for their morphisms

## Proof depends on

- [Finite locally constant sheaves are represented by finite étale coverings](finite-locally-constant-sheaves-are-representable.md),
  for the representing scheme
- [Morphisms of torsors and trivial torsors](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/is-iso-and-nonempty-iso-trivial-iff.md), for the
  local triviality of a torsor
- [The small étale site is subcanonical](small-etale-site-is-subcanonical.md), for the action on
  $V$ by Yoneda

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 59.85.1 (Tag 0A5G), its proof ("Such a torsor is clearly a finite locally constant sheaf.
  Hence $\mathcal{F}$ is representable by a scheme $V$ finite étale over $X$"); Lemma 59.64.4 (Tag
  03RV).
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé XI, §4, the opening, p. 225 (a
  base scheme with no further hypothesis), Définition 4.1, p. 226, and Corollaire 4.3, p. 227 (a
  principal bundle under an affine flat group is affine and flat over the base); §5, p. 231 (for a
  constant group, a principal bundle is a principal covering).
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: Remark 11.2 and Example 11.3, p. 78.
