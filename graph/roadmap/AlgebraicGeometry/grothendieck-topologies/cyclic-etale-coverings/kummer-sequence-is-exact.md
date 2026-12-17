# The Kummer sequence is exact on the étale site

Let $X$ be a scheme and $n \ge 1$ an integer that is not divisible by the characteristic of any
residue field of $X$. Then the Kummer sequence of sheaves on the small étale site of $X$
([Kummer Sequence](../etale-cohomology/tate-twists-and-kummer-theory/small-etale-torsion-coefficients/kummer-sequence.md))

$$0 \to \mu_n \to \mathbb{G}_m \xrightarrow{\ t \mapsto t^n\ } \mathbb{G}_m \to 0,$$

where $\mathbb{G}_m(U) = \Gamma(U, \mathcal{O}_U)^\times$ and $\mu_n$ is the kernel of the $n$-th
power map, is short exact
([Kummer Exactness](../etale-cohomology/tate-twists-and-kummer-theory/small-etale-torsion-coefficients/kummer-exactness.md)):
the $n$-th power map is an epimorphism of sheaves on $X_{\mathrm{et}}$. Moreover $\mu_n$ is
represented by a finite étale group scheme over $X$.

For any scheme, the exactness is Lemma 59.28.1 of the Stacks Project, whose hypothesis
$n \in \Gamma(X, \mathcal{O}_X)^\times$ says that $n$ is not divisible by the characteristic of any
residue field of $X$.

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
