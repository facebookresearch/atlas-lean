# A coherent sheaf with constant fibre dimension is locally free

Let $V$ be a variety over a field $k$ and $\mathcal{M}$ a coherent $\mathcal{O}_V$-module. For a closed
point $v$ of $V$, with maximal ideal $\mathfrak{m}_v$ of $\mathcal{O}_{V,v}$ and residue field
$\kappa(v)$, let $\mathcal{M}(v) = \mathcal{M}_v / \mathfrak{m}_v \mathcal{M}_v$, a finite-dimensional
$\kappa(v)$-vector space. If $\dim_{\kappa(v)} \mathcal{M}(v) = n$ for every closed point $v$ of $V$,
then $\mathcal{M}$ is locally free of rank $n$.

Milne's proof: the question is local, so let $V = \operatorname{Spm} A$ be affine, $\mathcal{M}$ the
sheaf of a finitely generated $A$-module $M$, and $\mathfrak{m}$ a maximal ideal of $A$. Elements
$x_1, \ldots, x_n$ of $M$ whose images form a basis of $M / \mathfrak{m} M$ define $A^n \to M$, which
is surjective after inverting some $f \notin \mathfrak{m}$, by Nakayama's lemma. Then $(A/\mathfrak{n})^n
\to M / \mathfrak{n} M$ is surjective, hence bijective, for every maximal ideal $\mathfrak{n}$, so the
kernel of $A^n \to M$ lies in $\mathfrak{n} A^n$ for every $\mathfrak{n}$, and it is $0$ as the maximal
ideals of an affine $k$-algebra meet in $0$.

Compare [the ring-theoretic statement with constant fibre rank at all primes](../../../../../RingTheory/modules/free-locus-and-rank-of-a-module/projective-of-is-reduced-of-finrank-fibe.md).

## Depends on

- [Geometrically reduced variety over a field](../../../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md), for varieties over $k$

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Algebraic Geometry*, course notes, version 5.10 (2008),
  <https://www.jmilne.org/math/CourseNotes/AG510.pdf>: Chapter 13 ("In this chapter, k is an arbitrary
  field"), Proposition 13.1 and its proof, p. 189 ("If M is a coherent 𝒪_V-module such that M(v) has
  constant dimension n for all v ∈ V, then M is a locally free of rank n"), with Lemma 13.2, p. 189
  ("Let A be an affine k-algebra. Then ⋂𝔪 = 0 (intersection of all maximal ideals in A)"), and the
  definition of M(v), p. 188 ("M(v) = M ⊗_A κ(v) = M/𝔪M").
