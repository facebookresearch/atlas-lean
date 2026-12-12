# The first étale cohomology of the multiplicative group is the Picard group

Let $X$ be a scheme and $\mathbb{G}_m$ the sheaf $U \mapsto \Gamma(U, \mathcal{O}_U)^\times$ on
$X_{\mathrm{et}}$. There is a canonical isomorphism

$$H^1(X_{\mathrm{et}}, \mathbb{G}_m) \cong \operatorname{Pic}(X),$$

where $\operatorname{Pic}(X)$ is the group of isomorphism classes of invertible
$\mathcal{O}_X$-modules: the class of an invertible sheaf $\mathcal{L}$ goes to the class of the
$\mathbb{G}_m$-torsor $U \mapsto \operatorname{Isom}(\mathcal{O}_U, \mathcal{L}|_U)$, and every
$\mathbb{G}_m$-torsor on $X_{\mathrm{et}}$ is trivial on a Zariski covering. For $X$ the spectrum of
a field this is the vanishing of $H^1$, Hilbert's Theorem 90 in its general form.

For any scheme, the identification is Theorem 59.24.1 of the Stacks Project:
$H^1_{\mathrm{et}}(X, \mathbb{G}_m) = H^1_{\mathrm{Zar}}(X, \mathbb{G}_m) = \operatorname{Pic}(X)$.

Proof, following the proof of that theorem, which works on the big étale site
$(\mathit{Sch}/X)_{\mathrm{et}}$ with its structure sheaf $\mathcal{O}$, whose units $\mathcal{O}^*$ restrict
to $\mathbb{G}_m$ on $X_{\mathrm{et}}$. By
[Big and small étale and Zariski sites have the same cohomology](../big-and-small-site-cohomology.md),
$H^1(X_{\mathrm{et}}, \mathbb{G}_m)$ is the first cohomology of $\mathcal{O}^*$ over $X$ on the big étale site.
The proof of Theorem 59.24.1 applies
[First cohomology of the units of a locally ringed site is its Picard group](../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/first-cohomology-of-units-is-the-picard-group.md)
to the big étale site, which identifies this group with $\operatorname{Pic}(\mathcal{O})$, and
[The Picard group of the big sites of a scheme](../picard-group-of-the-big-sites-of-a-scheme.md)
identifies $\operatorname{Pic}(\mathcal{O})$ with $\operatorname{Pic}(X)$.

## Depends on

- [Multiplicative Sheaf](../../not-yet-classified/small-etale-torsion-coefficients/multiplicative-sheaf.md),
  for the sheaf $\mathbb{G}_m$ on the small étale site

## Proof depends on

- [Big and small étale and Zariski sites have the same cohomology](../big-and-small-site-cohomology.md),
  for passing from the small to the big étale site
- [First cohomology of the units of a locally ringed site is its Picard group](../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/first-cohomology-of-units-is-the-picard-group.md),
  applied to the big étale site of $X$
- [The Picard group of the big sites of a scheme](../picard-group-of-the-big-sites-of-a-scheme.md),
  for $\operatorname{Pic}(\mathcal{O}) \cong \operatorname{Pic}(X)$ on the big étale site

## Sources

- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: Theorem 11.4 and its sketch of proof, pp.
  78–80; Corollary 11.6 and the remark after it, p. 80; Proposition 10.6, p. 73.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé XI, Proposition 5.1, p. 232, and Corollaire 5.3, pp. 232–233.
- The Stacks Project, Tag 03P8 (Theorem 59.24.1), <https://stacks.math.columbia.edu/tag/03P8>, for
  any scheme, and its proof, which applies Lemma 21.6.1 (Tag 040E) to the big site and identifies its
  Picard group with that of $X$; Lemma 59.20.3 (Tag 03YX), <https://stacks.math.columbia.edu/tag/03YX>,
  for the agreement of big and small étale cohomology; and Tag 03AJ (Lemma 21.4.3),
  <https://stacks.math.columbia.edu/tag/03AJ>.
