# Subobject lattices in a topos are Heyting algebras

Let $\mathcal E$ be an elementary topos. For every object $A$, the partially ordered set
$\mathrm{Sub}(A)$ of subobjects of $A$ is a Heyting algebra, and this structure is natural in $A$:
pullback along any arrow $k:A\to B$ is a morphism of Heyting algebras
$k^{-1}:\mathrm{Sub}(B)\to\mathrm{Sub}(A)$. Internally, for every object $A$ the power object $PA$ is an
internal Heyting algebra, naturally in $A$; in particular so is the subobject classifier
$\Omega=P1$, with operations $\wedge,\vee,\Rightarrow:\Omega\times\Omega\to\Omega$ and the negation
$\neg:\Omega\to\Omega$. The negation is the characteristic map of $\mathrm{false}:1\to\Omega$, where
$\mathrm{false}$ classifies $0\rightarrowtail1$.

## Depends on

- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §IV.8, Theorem 1 (External) and Theorem 1 (Internal), and
  (14)–(16) for $\mathrm{false}$ and $\neg$.
