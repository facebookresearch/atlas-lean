# The ℓ-adic map on homomorphisms of abelian varieties is injective with torsion-free cokernel

Let $A$ and $B$ be [abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$, of dimensions $g$
and $h$, $\ell$ a prime different from the characteristic of $k$, and $T_\ell A$, $T_\ell B$ their
[Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md). The natural map

$$\operatorname{Hom}(A, B) \otimes_{\mathbb{Z}} \mathbb{Z}_\ell \to \operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, T_\ell B), \qquad \alpha \otimes c \mapsto c \, T_\ell \alpha,$$

is injective, with torsion-free cokernel. Hence $\operatorname{Hom}(A, B)$ is a free $\mathbb{Z}$-module
of finite rank at most $4 g h$.

This is Milne's Theorem I.10.15 and Theorem 12.5 of his 1986 survey. It strengthens the injectivity
of $\operatorname{Hom}(A, B) \to \operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, T_\ell B)$ in
[Homomorphisms of abelian varieties are determined by their action on Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md).

The group $\operatorname{Hom}(A, B)$ is finitely generated
([Homomorphism groups of abelian varieties are finitely generated](finite-generation-of-homomorphism-groups.md))
and torsion-free
([Homomorphisms of abelian varieties are determined by their action on Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md),
item 2), so it has a basis $e_1, \dots, e_r$, and $\operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, T_\ell B)$
is torsion-free because $T_\ell B$ is. Suppose that $\sum_i a_i T_\ell e_i = 0$ with $a_i \in \mathbb{Z}_\ell$
not all $0$; dividing by a power of $\ell$, some $a_j$ is a unit. Choose integers
$n_i \equiv a_i \bmod \ell$. Then $T_\ell(\sum_i n_i e_i) = \sum_i (n_i - a_i) T_\ell e_i$ is divisible by
$\ell$, so $\sum_i n_i e_i$ is divisible by $\ell$ in $\operatorname{Hom}(A, B)$
([Divisibility of a homomorphism of abelian varieties is detected on Tate modules](divisibility-and-tate-modules.md)),
and every $n_i$ is divisible by $\ell$, which contradicts $n_j \equiv a_j \bmod \ell$. So the map is
injective. For the cokernel, let $\psi \in \operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, T_\ell B)$
with $\ell \psi = \sum_i a_i T_\ell e_i$, choose integers $n_i \equiv a_i \bmod \ell$ and write
$a_i - n_i = \ell b_i$. As before $\sum_i n_i e_i = \ell \beta$ for some $\beta \in \operatorname{Hom}(A, B)$,
so $\ell \psi = \ell (T_\ell \beta + \sum_i b_i T_\ell e_i)$ and, by torsion-freeness,
$\psi = T_\ell \beta + \sum_i b_i T_\ell e_i$ lies in the image; primes other than $\ell$ act
invertibly on both sides. Finally, $A_{\ell^m}(k^{\mathrm{sep}})$ has $\ell^{2 g m}$ points and its
$\ell$-torsion has $\ell^{2g}$, so it is a product of $2g$ cyclic groups of order $\ell^m$; with the
surjective transition maps this gives $T_\ell A \cong \mathbb{Z}_\ell^{2g}$, likewise
$T_\ell B \cong \mathbb{Z}_\ell^{2h}$, and the injectivity gives $r \le 4 g h$.

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over a field
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/abelian-schemes/homomorphisms-of-abelian-schemes.md), for
  the group $\operatorname{Hom}(A, B)$
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md),
  for $T_\ell A$ and $T_\ell \alpha$

## Proof depends on

- [Homomorphism groups of abelian varieties are finitely generated](finite-generation-of-homomorphism-groups.md),
  for a finite basis
- [Homomorphisms of abelian varieties are determined by their action on Tate modules](homomorphisms-of-abelian-varieties-and-tate-modules.md),
  for the torsion-freeness of $\operatorname{Hom}(A, B)$ and of $T_\ell B$ (its item 2 and its
  proof)
- [Divisibility of a homomorphism of abelian varieties is detected on Tate modules](divisibility-and-tate-modules.md),
  for the divisibility by $\ell$ in $\operatorname{Hom}(A, B)$
- [Isogenies of abelian schemes](../../../abelian-varieties/abelian-schemes/isogenies-of-abelian-schemes.md), for the $\ell^{2 g m}$ points of
  $A$ killed by $\ell^m$ over $k^{\mathrm{sep}}$ and the surjectivity of multiplication by $\ell$
  (its items 2 and 3)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, Lemmas 10.3 and 10.4, p. 44,
  Proposition 10.5, p. 45; Theorem 10.15, p. 49, and its proof, pp. 49–50.
- J. S. Milne, *Abelian varieties*, in *Arithmetic Geometry* (Proceedings of the Conference on
  Arithmetic Geometry, Storrs, 1984), Springer, 1986, 103–150, <https://www.jmilne.org/math/articles/1986b.pdf>:
  §12, Theorem 12.5, p. 123, and its proof, p. 124.
