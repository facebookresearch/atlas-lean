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

The $j$-closure is natural in $E$ (it commutes with pullback of subobjects along arrows into $E$)
and satisfies $A\le\bar A$, $\bar{\bar A}=\bar A$ and $\overline{A\wedge B}=\bar A\wedge\bar B$;
Mac Lane–Moerdijk show that an arrow $j:\Omega\to\Omega$ is a Lawvere–Tierney topology exactly
when the operator it induces in this way has these three properties, and that every natural
operator on subobjects with these properties comes from a unique Lawvere–Tierney topology.

## Depends on

- [Elementary topos](../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §V.1, the definition (1)(a)–(c), the closure (5) and
  (5′), dense and closed subobjects, and Proposition 1; §IV.6, (4), for the internal meet (with
  $\Omega=P1$).
