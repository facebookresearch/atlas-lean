# The Kummer sequence is exact on the étale site

Let $X$ be a scheme and $n \ge 1$ an integer that is not divisible by the characteristic of any
residue field of $X$. Then the Kummer sequence of sheaves on the small étale site of $X$
([Kummer Sequence](../../not-yet-classified/small-etale-torsion-coefficients/kummer-sequence.md))

$$0 \to \mu_n \to \mathbb{G}_m \xrightarrow{\ t \mapsto t^n\ } \mathbb{G}_m \to 0,$$

where $\mathbb{G}_m(U) = \Gamma(U, \mathcal{O}_U)^\times$ and $\mu_n$ is the kernel of the $n$-th
power map, is short exact
([Kummer Exactness](../../not-yet-classified/small-etale-torsion-coefficients/kummer-exactness.md)):
the $n$-th power map is an epimorphism of sheaves on $X_{\mathrm{et}}$. Moreover $\mu_n$ is
represented by a finite étale group scheme over $X$.

For any scheme, the exactness is Lemma 59.28.1 of the Stacks Project, whose hypothesis
$n \in \Gamma(X, \mathcal{O}_X)^\times$ says that $n$ is not divisible by the characteristic of any
residue field of $X$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- that a sequence of sheaves on $X_{\mathrm{et}}$ is exact when it is exact on the stalks at the
  geometric points, which are the strictly henselian local rings $\mathcal{O}_{X, \bar x}$ (Milne,
  *Lectures on Étale Cohomology*, the reduction at the start of Example 7.9 (a), for the locally
  noetherian schemes of those notes);
- that every unit $a$ of a strictly henselian local ring in which $n$ is invertible is an $n$-th
  power, since $T^n - a$ has a simple root in the separably closed residue field (the same
  example);
- that $\mu_n = \operatorname{Spec} \mathcal{O}_X[t]/(t^n - 1)$ is finite and locally free of rank
  $n$, and étale exactly when $n$ is invertible on $X$, and that the $n$-th power map of
  $\mathbb{G}_m$ is finite and locally free of rank $n$, hence faithfully flat (Grothendieck, SGA 1,
  XI, Proposition 6.1 and its proof, which give the exactness in the sense of principal bundles on
  any scheme); it is étale when $n$ is invertible, so that a unit becomes an $n$-th power on an
  étale covering.

## Depends on

- [Kummer Sequence](../../not-yet-classified/small-etale-torsion-coefficients/kummer-sequence.md),
  for the sequence $\mu_n \to \mathbb{G}_m \to \mathbb{G}_m$ on the small étale site
- [Kummer Exactness](../../not-yet-classified/small-etale-torsion-coefficients/kummer-exactness.md),
  for its short exactness

## Sources

- The Stacks Project, Tag 03PL (Lemma 59.28.1), <https://stacks.math.columbia.edu/tag/03PL>, and
  its proof: the Kummer sequence is short exact on the small and the big étale site of any scheme
  $S$ with $n \in \mathcal{O}_S^*$.
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013),
  <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: Example 7.9 (a), the Kummer sequence, p. 53.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé XI, Proposition 6.1 and its proof, pp. 233–234.
