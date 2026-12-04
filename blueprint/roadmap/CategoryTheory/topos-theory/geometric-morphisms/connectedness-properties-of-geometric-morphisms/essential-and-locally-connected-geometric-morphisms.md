# Essential and locally connected geometric morphisms

Let $p:\mathcal E\to\mathcal S$ be a geometric morphism of elementary toposes.
It is **essential** if $p^*$ has a left adjoint $p_!$.
It is **locally connected** if $p^*$ has an $\mathcal S$-indexed left adjoint, in the
terminology of *Sketches of an Elephant* that the cited paper adopts; that left adjoint has an
underlying ordinary left adjoint $p_!$ of $p^*$, so a locally connected morphism is essential.

Merely having an ordinary left adjoint is the essential condition, not the locally connected
condition. No connectedness assumption is imposed. If $p$ is locally connected, $p^*$ preserves
$\mathcal S$-indexed products; in particular it is a cartesian closed functor, preserving
exponentials by its canonical comparison maps.

## Depends on

- [Geometric morphism](geometric-morphism.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §VII.2, paragraph after Theorem 2, for essential morphisms.
- P. T. Johnstone, *Remarks on punctual local connectedness*, Theory and Applications of
  Categories 25 (2011), 51–63, §1, opening paragraph (p. 52), with its citation to
  *Sketches of an Elephant*, C3.3.1. [Paper](https://tac.mta.ca/tac/volumes/25/3/25-03.pdf).
- P. T. Johnstone, *Sketches of an Elephant*, vol. 1, Oxford University Press, 2002,
  §A4.1, paragraph introducing essential morphisms before Lemma A4.1.5.
