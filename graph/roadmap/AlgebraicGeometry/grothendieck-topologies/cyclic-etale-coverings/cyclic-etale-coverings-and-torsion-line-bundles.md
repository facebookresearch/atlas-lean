# Cyclic étale coverings and torsion line bundles

Let $k$ be a separably closed field, $V$ a complete connected nonsingular variety over $k$, $P$ a
point of $V$, and $n \ge 1$ an integer not divisible by the characteristic of $k$. Write
$\operatorname{Pic}(V)_n$ for the subgroup of elements of $\operatorname{Pic}(V)$ killed by $n$.

1. (Coverings.) There is a bijection
   $\operatorname{Hom}_{\mathrm{cont}}(\pi_1(V, P), \mathbb{Z}/n\mathbb{Z}) \cong \operatorname{Pic}(V)_n$,
   which Milne writes as an isomorphism. Let $D$ be a divisor whose class in
   $\operatorname{Pic}(V)$ has exact order $n$, and $nD = \operatorname{div}(g)$ with
   $g \in k(V)^\times$. Then the Kummer extension $k(V)(g^{1/n})$ has degree $n$ over $k(V)$, and
   the class of $D$ corresponds to the normalization of $V$ in it, which is étale over $V$; every
   connected Galois covering of $V$ with group $\mathbb{Z}/n\mathbb{Z}$ is obtained in this way. A
   class of smaller order corresponds to a covering that is not connected, such as the trivial
   covering, $n$ disjoint copies of $V$, for the class $0$.
2. (Cohomological form.) The Kummer sequence $0 \to \mu_n \to \mathbb{G}_m \to \mathbb{G}_m \to 0$,
   with $t \mapsto t^n$ on the right, is exact on $V_{\mathrm{et}}$. With
   $H^1(V_{\mathrm{et}}, \mathbb{G}_m) = \operatorname{Pic}(V)$ and
   $H^0(V, \mathcal{O}_V^\times) = k^\times$, which is $n$-divisible, its cohomology sequence gives an
   isomorphism $H^1(V_{\mathrm{et}}, \mu_n) \cong \operatorname{Pic}(V)_n$.

As $k$ contains $n$ distinct $n$-th roots of $1$, the choice of a primitive one identifies $\mu_n$
with the constant sheaf $\mathbb{Z}/n\mathbb{Z}$, and
[first cohomology with finite coefficients](../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md)
identifies $H^1(V_{\mathrm{et}}, \mathbb{Z}/n\mathbb{Z})$ with
$\operatorname{Hom}_{\mathrm{cont}}(\pi_1(V, P), \mathbb{Z}/n\mathbb{Z})$; so 2 also gives a bijection
as in 1, and in either form the two groups have the same number of elements.

For 2, the Kummer sequence is exact on $V_{\mathrm{et}}$ because $n$ is invertible on $V$
([The Kummer sequence is exact on the étale site](kummer-sequence-is-exact.md)),
and its cohomology sequence reads

$$H^0(V, \mathcal{O}_V^\times) \xrightarrow{\ n\ } H^0(V, \mathcal{O}_V^\times) \to H^1(V_{\mathrm{et}}, \mu_n) \to H^1(V_{\mathrm{et}}, \mathbb{G}_m) \xrightarrow{\ n\ } H^1(V_{\mathrm{et}}, \mathbb{G}_m).$$

Here $H^1(V_{\mathrm{et}}, \mathbb{G}_m) = \operatorname{Pic}(V)$
([The first étale cohomology of the multiplicative group is the Picard group](etale-cohomology-of-the-multiplicative-group.md)),
and $H^0(V, \mathcal{O}_V^\times) = k^\times$, in which every element is an $n$-th power
([Global units of a complete connected variety over a separably closed field](global-units-of-a-complete-variety.md)),
so the first map is surjective and $H^1(V_{\mathrm{et}}, \mu_n) \cong \operatorname{Pic}(V)_n$.

For 1, write $K = k(V)$ and fix a primitive $n$-th root of 1, $\zeta \in k$. As $V$ is normal and
connected, a Galois covering of $V$ with group $\mathbb{Z}/n\mathbb{Z}$, connected or not, is the
normalization of $V$ in its generic fibre, a Galois $K$-algebra with group $\mathbb{Z}/n\mathbb{Z}$;
the Galois $K$-algebras that arise are those whose normalization is étale over $V$, and a connected
covering is the normalization of $V$ in a field
([Finite étale coverings of a normal scheme and its function field](etale-coverings-of-a-normal-scheme.md),
item 2). Since $\zeta$ identifies $\mathbb{Z}/n\mathbb{Z}$ with the group $\mu_n$ of $n$-th roots of
1 in $K$, Kummer theory
([Kummer theory for abelian extensions of exponent dividing n](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/kummer-theory.md))
identifies these $K$-algebras, which correspond to the continuous homomorphisms
$\operatorname{Gal}(K^{\mathrm{sep}}/K) \to \mu_n$, with the classes of $g \in K^\times$ modulo
$K^{\times n}$, the class of $g$ giving $K[T]/(T^n - g)$, on which $1 \in \mathbb{Z}/n\mathbb{Z}$ acts
by $T \mapsto \zeta T$. Its normalization is étale over $V$ exactly when $n$ divides
$\operatorname{ord}_Z(g)$ for every prime divisor $Z$ of $V$
([Purity for Kummer coverings of a nonsingular variety](purity-for-kummer-coverings.md)),
that is, when $\operatorname{div}(g) = nD$ for a divisor $D$, whose class then lies in
$\operatorname{Pic}(V)_n$. The class of $D$ determines that of $g$: replacing $D$ by
$D + \operatorname{div}(h)$ replaces $g$ by $g h^n$ times a unit on $V$, a constant, which is an
$n$-th power ([Global units of a complete connected variety over a separably closed field](global-units-of-a-complete-variety.md));
and $D$ is principal, $D = \operatorname{div}(h)$, exactly when $g h^{-n}$ is a constant, that is,
when $g$ is an $n$-th power. So $D \mapsto g$ is an isomorphism of groups from
$\operatorname{Pic}(V)_n$ onto the classes of the $g$ with étale normalization, and the
classification of Galois coverings by continuous homomorphisms from $\pi_1(V, P)$
([The étale fundamental group and first étale cohomology with finite coefficients](../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
item 2) gives the bijection of 1.

In particular the class of $g$ modulo $K^{\times n}$ has the order of the class of $D$, and by Kummer
theory that order is the degree of $K(g^{1/n})$ over $K$. When it is $n$, $T^n - g$ is irreducible,
$K[T]/(T^n - g)$ is the Kummer extension $K(g^{1/n})$, of degree $n$, and the covering of the class
of $D$ is the normalization of $V$ in it, which is integral, hence connected, as $V$ is integral.
When it is smaller than $n$, $K[T]/(T^n - g)$ is not a field, so the covering is not connected; for
the class $0$, $g = h^n$ with $h \in K^\times$, $K[T]/(T^n - g)$ is the product of the $n$ fields
$K[T]/(T - \zeta^i h)$, and the covering is the trivial one, $n$ disjoint copies of $V$. A connected
Galois covering with group $\mathbb{Z}/n\mathbb{Z}$ is the normalization of $V$ in a field, so its
class has exact order $n$.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md),
  for varieties over a field
- [The étale fundamental group and first étale cohomology with finite coefficients](../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  for $\pi_1(V, P)$ and the identification of $H^1$ with homomorphisms from it
- [Kummer Exactness](../etale-cohomology/small-etale-torsion-coefficients/kummer-exactness.md), for
  the Kummer sequence on the small étale site and its exactness
- [The first étale cohomology of the multiplicative group is the Picard group](etale-cohomology-of-the-multiplicative-group.md),
  for $H^1(V_{\mathrm{et}}, \mathbb{G}_m) = \operatorname{Pic}(V)$ in 2

## Proof depends on

- [The Kummer sequence is exact on the étale site](kummer-sequence-is-exact.md),
  for 2
- [The first étale cohomology of the multiplicative group is the Picard group](etale-cohomology-of-the-multiplicative-group.md),
  for $H^1(V_{\mathrm{et}}, \mathbb{G}_m) = \operatorname{Pic}(V)$
- [Global units of a complete connected variety over a separably closed field](global-units-of-a-complete-variety.md),
  for $H^0(V, \mathcal{O}_V^\times) = k^\times$ and its $n$-divisibility, in 1 and 2
- [Finite étale coverings of a normal scheme and its function field](etale-coverings-of-a-normal-scheme.md),
  for the coverings of $V$ as normalizations in $K$-algebras, a connected one in a field (its item 2)
- [Kummer theory for abelian extensions of exponent dividing n](../../../FieldTheory/galois-theory/kummer-theory-and-cyclotomic-extensions/kummer-theory.md),
  for the Galois $K$-algebras with group $\mathbb{Z}/n\mathbb{Z}$ and the degree of $K(g^{1/n})$
- [Purity for Kummer coverings of a nonsingular variety](purity-for-kummer-coverings.md),
  for the criterion of étaleness
- [The étale fundamental group and first étale cohomology with finite coefficients](../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  for the classification of the Galois coverings of $V$ with group $\mathbb{Z}/n\mathbb{Z}$ by the
  continuous homomorphisms $\pi_1(V, P) \to \mathbb{Z}/n\mathbb{Z}$ (its item 2), in the proof of 1
  and in passing between the two forms

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter III, §9, its first paragraph, p. 113 (a Galois covering with group $G$ is a finite étale map $W \to V$ with a free action of $G$ on $W$ over $V$ whose quotient is $V$, connected or not); Lemma 9.2 and its proof, p. 114, whose construction through $k(V)(g^{1/n})$ gives the connected coverings; for a proof through étale cohomology Milne
  refers to his *Étale Cohomology*, III 4.11.
- J. S. Milne, *Lectures on Étale Cohomology*, course notes, version 2.21 (2013), <https://www.jmilne.org/math/CourseNotes/LEC.pdf>: Example 7.9 (the Kummer sequence), p. 53; Corollary 11.6, p. 80; the proof of
  Proposition 14.2, p. 90, which applies the Kummer sequence in the same way to curves over an
  algebraically closed field.
- The Stacks Project, Section 59.28 (Tag 03PK), <https://stacks.math.columbia.edu/tag/03PK>: Lemma
  59.28.1 (Tag 03PL), the exactness of the Kummer sequence on the étale site when $n$ is invertible,
  and the long exact cohomology sequence after it, which uses
  $H^1(S_{\mathrm{et}}, \mathbb{G}_m) = \operatorname{Pic}(S)$ (Theorem 59.24.1, Tag 03P8); and Lemma
  33.9.3 (Tag 0BUG), <https://stacks.math.columbia.edu/tag/0BUG>, on $H^0$ of the structure sheaf of a
  proper scheme over a field.
- J. S. Milne, *Étale Cohomology*, Princeton University Press, 1980: III 4.11, as cited by Milne,
  *Abelian Varieties*, p. 114 (not read).
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in
  Mathematics 224, Springer, 1971; read in the annotated edition of the Société Mathématique de
  France (Documents Mathématiques 3, 2003), arXiv:math/0206203v2, whose page numbers are given:
  Exposé X, Théorème 3.1, p. 212, the purity theorem Milne cites; Exposé XI, Proposition 6.4, pp.
  234–235, and Corollaires 6.5 and 6.6, p. 235 (the Kummer sequence and the exact sequence
  $0 \to H^0(S, \mathcal{O}_S)^\times / n \to H^1(S, \mu_n) \to \operatorname{Pic}(S)_n \to 0$, with
  $H^1(S, \mu_n) \cong K^\times / K^{\times n}$ for the spectrum of a field and
  $\operatorname{Hom}(\pi_1(S), \mathbb{Z}/n\mathbb{Z}) \cong \operatorname{Pic}(S)_n$ for $S$ proper
  and connected over an algebraically closed field).
