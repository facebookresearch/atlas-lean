# Lawvere–Tierney topology

Let $\mathcal E$ be an elementary topos with subobject classifier $\mathrm{true}:1\to\Omega$, and
let $\wedge:\Omega\times\Omega\to\Omega$ be the internal meet of $\Omega$. A **Lawvere–Tierney
topology** on $\mathcal E$ is an arrow $j:\Omega\to\Omega$ such that

- (a) $j\circ\mathrm{true}=\mathrm{true}$;
- (b) $j\circ j=j$;
- (c) $j\circ\wedge=\wedge\circ(j\times j)$.

For a subobject $A\rightarrowtail E$ with characteristic arrow $\chi_A:E\to\Omega$, its
**$j$-closure** $\bar A\rightarrowtail E$ is the subobject classified by $j\circ\chi_A$. The
subobject $A$ is **$j$-dense** in $E$ when $\bar A=E$, and **$j$-closed** when $\bar A=A$.

The $j$-closure is natural in $E$: for $f:E'\to E$ and $A\in\mathrm{Sub}(E)$,
$f^{-1}(\bar A)=\overline{f^{-1}A}$.

## Depends on

- [Elementary topos](../../elementary-toposes/is-topos.md)
- [Subobject lattices in a topos are Heyting algebras](../generalized-elements-and-satisfaction/heyting-algebra-of-subobjects.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §V.1, the definition (1)(a)–(c), the closure (5) and
  (5′), (6), and dense and closed subobjects; §IV.6, (3), for the internal meet.
