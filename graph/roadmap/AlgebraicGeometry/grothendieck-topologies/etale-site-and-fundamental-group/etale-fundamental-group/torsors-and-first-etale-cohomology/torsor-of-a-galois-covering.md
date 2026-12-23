# The torsor of a Galois covering

Let $X$ be a scheme and $M$ a finite abelian group. A *Galois covering* of $X$ with group $M$ is a scheme
$P$ étale over $X$, with $P \to X$ surjective, together with a right action of $M$ on $P$ by
automorphisms over $X$ such that the morphism

$$\coprod_{m \in M} P \longrightarrow P \times_X P, \qquad (p \text{ in the copy } m) \mapsto
(p, p \cdot m),$$

is an isomorphism. For a ring $R$ over which $M$ is a module, the sheaf
$U \mapsto \operatorname{Hom}_X(U, P)$ on the small étale site $X_{\mathrm{et}}$ is a torsor under
the sheaf of $R$-modules of locally constant $M$-valued functions, which is the constant sheaf of
$M$: a locally constant function $s \colon U \to M$ acts on a point $p \colon U \to P$ by the action
of $m$ on the open and closed part of $U$ where $s = m$.

The action on a point is bijective by the isomorphism $P \times M \cong P \times_X P$, and the
sheaf has points locally, since $\{P \to X\}$ is an étale covering over which the diagonal is a
point.

## Depends on

- [The small étale site is subcanonical](small-etale-site-is-subcanonical.md), for the sheaf
  $U \mapsto \operatorname{Hom}_X(U, P)$
- [The constant sheaf on the small étale site](constant-sheaf-on-the-small-etale-site.md), for the
  sheaf of locally constant functions
- [Sheaf Torsor](../../../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/sheaf-torsor.md), for torsors

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 59.85.1 (Tag 0A5G), its proof ("a scheme $V$ finite étale over $X$ with an $M$-action which
  turns it into an $M$-torsor over $X$ gives rise to a cohomology class").
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: Remark 11.2 and Example 11.3, p. 78 (Galois
  coverings with a finite group $G$ are the principal homogeneous spaces for the constant sheaf $G$).
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé XI, §4, the definition of a
  formally principal homogeneous scheme ($P \times_S G \to P \times_S P$ an isomorphism), p. 226,
  and Proposition 4.2, pp. 226–227.
