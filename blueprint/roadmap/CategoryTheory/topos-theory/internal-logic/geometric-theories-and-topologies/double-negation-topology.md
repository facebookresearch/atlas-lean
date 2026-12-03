# Double negation is a Lawvere–Tierney topology

Let $\mathcal E$ be an elementary topos with subobject classifier $\mathrm{true}:1\to\Omega$. Let
$\mathrm{false}:1\to\Omega$ classify the subobject $0\rightarrowtail1$, and let
$\neg:\Omega\to\Omega$ be the negation of the internal Heyting algebra $\Omega$; it is the
characteristic arrow of $\mathrm{false}:1\rightarrowtail\Omega$. Then:

1. the arrow $\neg\neg=\neg\circ\neg:\Omega\to\Omega$ is a Lawvere–Tierney topology on
   $\mathcal E$;
2. the full subcategory $\mathrm{Sh}_{\neg\neg}(\mathcal E)$ of $\neg\neg$-sheaves is a Boolean
   topos.

Here, for a Lawvere–Tierney topology $j$, an object $F$ of $\mathcal E$ is a **$j$-sheaf** if for
every $j$-dense monomorphism $m:A\rightarrowtail E$, composition with $m$ is a bijection
$\mathrm{Hom}(E,F)\to\mathrm{Hom}(A,F)$; the $j$-sheaves form a full subcategory
$\mathrm{Sh}_j(\mathcal E)$, which is a topos. A topos is **Boolean** if its subobject classifier
is an internal Boolean algebra; equivalently, its negation satisfies $\neg\neg=\mathrm{id}$, or
again, the subobject lattice of every object is a Boolean algebra.

## Depends on

- [Lawvere–Tierney topology](lawvere-tierney-topology.md)
- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §VI.1, Theorem 3, and Proposition 1 for the equivalent
  forms of Booleanness; §V.1, the remark on double negation after Theorem 2; §V.2, the definition of
  sheaves for a Lawvere–Tierney topology and Theorem 5 ($\mathrm{Sh}_j(\mathcal E)$ is a topos);
  §IV.8, Theorem 1 and (14)–(16), for the negation of $\Omega$ and $\mathrm{false}$.
