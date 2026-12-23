# Points of order dividing n over a separably closed field

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-scheme.md) of dimension $g$ over a
separably closed field $k$, and $n \ge 1$ an integer not divisible by the characteristic of $k$. Then
the group $A_n(k) = \operatorname{Ker}(n \colon A(k) \to A(k))$ of points of order dividing $n$ has
order $n^{2g}$, and it is a free $\mathbb{Z}/n\mathbb{Z}$-module of rank $2g$.

The kernel $A[n]$ of $n_A$, its fibre over $0$, is finite and étale over $k$: $n_A$ is
[finite and flat](multiplication-by-n-is-finite-flat-and-surjective.md), and it is
[étale](../../flatness-and-etaleness-criteria-steps/etale-homomorphisms-of-smooth-groups.md) for
$g \ge 1$; for $g = 0$, $A = \operatorname{Spec} k$ and $A[n] = \operatorname{Spec} k$ is étale over
$k$. Its rank over $k$ is the
[degree of n_A](degree-of-multiplication-by-n.md), $n^{2g}$. A scheme étale over $k$ is a disjoint
union of spectra of finite separable extensions of $k$ (the Stacks project, version of 14 July 2026,
Étale Cohomology, Proposition 59.26.2 (1), Tag 03PC), which over a separably closed field are all
$k$; so $A[n]$ is the disjoint union of $n^{2g}$ copies of
$\operatorname{Spec} k$, the constant scheme on its $k$-points $A_n(k)$
([a finite étale scheme over a separably closed field is constant](../../../group-schemes/constant-group-schemes/finite-etale-iso-constant.md)),
and $|A_n(k)| = n^{2g}$. The same holds for every $m$ dividing $n$, so $|A_m(k)| = m^{2g}$, and
[the lemma on torsion counts](torsion-of-a-finite-abelian-group-with-prescribed-counts.md), applied to
$H = A_n(k)$ with $r = 2g$, gives $A_n(k) \cong (\mathbb{Z}/n\mathbb{Z})^{2g}$.

The group $A_n(K)$, for $K$ a separable closure of a field of definition, is the group acting on the
[Galois covering given by multiplication by n](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/multiplication-by-n-as-a-galois-covering.md)
and on which the Galois group acts; its finiteness and its identification with the $K$-points of
$A[n]$ are the inputs of that covering.

## Depends on

- [Separably closed field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/root-tests-for-separably-closed-fields/splitting-separable-polynomials.md)
- [Abelian scheme](../../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$

## Proof depends on

- [The structure map of a separable extension of a separably closed field is bijective](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-extensions-over-separably-closed-field/root-tests-for-separably-closed-fields/separable-extensions-of-the-base.md)
- [Multiplication by n is finite, flat and surjective](multiplication-by-n-is-finite-flat-and-surjective.md),
  for $A[n]$ finite and flat over $k$
- [Étaleness of multiplication by n on an abelian variety](../../flatness-and-etaleness-criteria-steps/etale-homomorphisms-of-smooth-groups.md),
  for $A[n]$ étale over $k$
- [Degree of multiplication by n](degree-of-multiplication-by-n.md), for the rank $n^{2g}$ of $A[n]$
- [A finite étale scheme over a separably closed field is constant](../../../group-schemes/constant-group-schemes/finite-etale-iso-constant.md),
  for $A[n]$ as the constant scheme on $A_n(k)$
- [Torsion of a finite abelian group with prescribed counts](torsion-of-a-finite-abelian-group-with-prescribed-counts.md),
  for the structure of $A_n(k)$

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Remark 7.3, p. 34.
- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Étale Cohomology, Proposition 59.26.2 (1) (Tag 03PC) (a
  morphism to $\operatorname{Spec} k$ is étale if and only if its source is a disjoint union of spectra
  of finite separable extensions of $k$).
