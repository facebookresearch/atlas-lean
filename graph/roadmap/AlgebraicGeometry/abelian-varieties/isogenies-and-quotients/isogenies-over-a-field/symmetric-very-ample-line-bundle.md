# A symmetric very ample line bundle on an abelian variety

Every [abelian variety](../../abelian-schemes/abelian-scheme.md) $A$ over a field $k$ has a very ample
line bundle $L$ that is symmetric: $(-1)_A^* L \cong L$, where $(-1)_A$ is the inverse map of $A$.

Milne's proof: by [projectivity](../../abelian-varieties-are-projective.md), $A$ has a very ample line
bundle $M$. As $(-1)_A$ is an automorphism of $A$, $(-1)_A^* M$ is very ample too, and so is $L = M
\otimes (-1)_A^* M$, by Milne's Proposition I.6.6 (a), whose proof shows that the sum of two very
ample divisors is very ample. As $(-1)_A \circ (-1)_A = 1_A$, $(-1)_A^* L \cong (-1)_A^* M \otimes M
\cong L$, so $L$ is symmetric.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$

## Proof depends on

- [Abelian varieties are projective](../../abelian-varieties-are-projective.md), for a very ample line
  bundle $M$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, the proof of Theorem 7.2, p. 33, with
  Theorem 6.4, pp. 29–30, and Proposition 6.6 (a) with its proof, p. 31.
