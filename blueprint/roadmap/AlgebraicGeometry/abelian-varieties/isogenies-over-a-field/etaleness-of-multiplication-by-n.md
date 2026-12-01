# Étaleness of multiplication by n

Let $A$ be an [abelian variety](../abelian-schemes/abelian-scheme.md) of dimension $g \ge 1$ over a
field $k$ and $n \ge 1$ an integer. If $k$ has characteristic $0$, multiplication by $n$, $n_A \colon
A \to A$, is étale; if $k$ has characteristic $p > 0$, $n_A$ is étale if and only if $p$ does not
divide $n$.

Milne's proof: as $A$ is commutative, $n_A$ is a homomorphism, and its differential at $0$ is
multiplication by $n$ on the tangent space $\operatorname{Tgt}_0(A)$, a $k$-vector space of dimension
$g \ge 1$; this map is an isomorphism exactly when $n$ is invertible in $k$, and it is zero otherwise.
In the first case $n_A$ is étale at $0$, hence, by homogeneity under translations, at every point; in
the second it is not étale at $0$.

With the [finiteness, flatness and surjectivity of n_A](multiplication-by-n-is-finite-flat-and-surjective.md),
this gives, over a separably closed field $K$ in which $n$ is invertible, the hypotheses under which
$n_{A_K}$ is a Galois covering with group $A_n(K)$ acting by translations (the page "Multiplication by
n as a Galois covering", item 1).

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$

## Proof depends on

- [Homomorphisms of abelian schemes and commutativity](../homomorphisms-of-abelian-schemes.md), for
  the commutativity of $A$, which makes $n_A$ a homomorphism
- [Flatness and étaleness criteria for homomorphisms of group schemes](../flatness-and-etaleness-criteria-steps/flatness-and-etaleness-criteria-for-group-schemes.md),
  for the étaleness of a homomorphism of smooth group schemes whose differential at the identity is an
  isomorphism, and the differential $n$ of multiplication by $n$ (its item 3)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Theorem 7.2 and the last paragraph of
  its proof, p. 33.
