# Torsors trivialized by a covering and Čech cohomology

Let $\mathcal{C}$ be a site, $M$ an abelian sheaf on $\mathcal{C}$ and
$\mathcal{U} = \{U_i \to U\}_{i \in I}$ a covering of an object $U$. The map
$\check{H}^1(\mathcal{U}, M) \to H^1(U, M)$ from the first Čech cohomology group of $\mathcal{U}$ is
injective, and through the bijection between torsors and first cohomology it identifies
$\check{H}^1(\mathcal{U}, M)$ with the set of isomorphism classes of $M|_U$-torsors whose
restriction to each $U_i$ is trivial.

For such a torsor $P$, choose sections $s_i \in P(U_i)$; on $U_i \times_U U_j$ the unique sections
$m_{ij}$ of $M$ with $s_i \cdot m_{ij} = s_j$ form a Čech 1-cocycle, whose class does not depend on
the choice of the $s_i$ and is the image of $P$.

## Depends on

- [Torsors and first cohomology](torsors-and-first-cohomology.md), for the bijection between
  torsors and $H^1$
- [Morphisms of torsors and trivial torsors](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/is-iso-and-nonempty-iso-trivial-iff.md), for
  trivial torsors as torsors with a section

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 21.10.4 (Tag 0A6G) and its proof.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `CategoryTheory.PresheafOfGroups.OneCocycle` and `CategoryTheory.PresheafOfGroups.H1`, in
  `Mathlib/CategoryTheory/Sites/NonabelianCohomology/H1.lean`, first nonabelian cohomology of a
  presheaf of groups for one family of objects.
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: Proposition 11.1, p. 77.
