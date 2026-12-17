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

## Expansion

This node is still to be broken down. A good expansion states and links:

- the bijection between first Čech cohomology with coefficients in $\mathrm{GL}_n$ and locally free
  sheaves of rank $n$, for the Zariski, étale and flat topologies (Milne, *Lectures on Étale
  Cohomology*, Theorem 11.4), whose key step is faithfully flat descent of modules and of their
  local freeness;
- the identification of first Čech cohomology with first cohomology for the commutative sheaf
  $\mathbb{G}_m$ (the same notes, Proposition 10.6 and Corollary 11.6, for the locally noetherian
  schemes of those notes), or, on any scheme, of $H^1(X_{\mathrm{et}}, \mathbb{G}_m)$ with the
  isomorphism classes of $\mathbb{G}_m$-torsors (Stacks Project, Lemma 21.4.3);
- the local triviality of principal bundles under $\mathrm{GL}_n$ and $\mathbb{G}_m$ (Grothendieck,
  SGA 1, XI, Proposition 5.1 and Corollaire 5.3).

## Depends on

- [Multiplicative Sheaf](../etale-cohomology/tate-twists-and-kummer-theory/small-etale-torsion-coefficients/multiplicative-sheaf.md),
  for the sheaf $\mathbb{G}_m$ on the small étale site

## Sources

- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: Theorem 11.4 and its sketch of proof, pp.
  78–80; Corollary 11.6 and the remark after it, p. 80; Proposition 10.6, p. 73.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé XI, Proposition 5.1, p. 232, and Corollaire 5.3, pp. 232–233.
- The Stacks Project, Tag 03P8 (Theorem 59.24.1), <https://stacks.math.columbia.edu/tag/03P8>, for
  any scheme, and Tag 03AJ (Lemma 21.4.3), <https://stacks.math.columbia.edu/tag/03AJ>.
