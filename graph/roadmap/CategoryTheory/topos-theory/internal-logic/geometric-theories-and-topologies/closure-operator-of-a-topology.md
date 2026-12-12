# Lawvere–Tierney topologies are the natural closure operators

Let $\mathcal E$ be an elementary topos. Every arrow $j:\Omega\to\Omega$ determines, by
$\mathrm{char}(\bar A)=j\circ\mathrm{char}(A)$, an operator $A\mapsto\bar A$ on $\mathrm{Sub}(E)$ for each
object $E$, natural in $E$. The arrow $j$ is a Lawvere–Tierney topology if and only if this operator
satisfies, for all $A,B\in\mathrm{Sub}(E)$,

$$
A\leq\bar A,\qquad\bar{\bar A}=\bar A,\qquad\overline{A\wedge B}=\bar A\wedge\bar B,
$$

that is, if it is a closure operator. Conversely, every operator on all the $\mathrm{Sub}(E)$ that is
natural in $E$ and has these three properties arises in this way from a unique Lawvere–Tierney
topology $j$.

## Depends on

- [Lawvere–Tierney topology](lawvere-tierney-topology.md)
- [Subobject lattices in a topos are Heyting algebras](../generalized-elements-and-satisfaction/heyting-algebra-of-subobjects.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic: A First Introduction to Topos Theory*,
  Universitext, Springer, 1992, [doi:10.1007/978-1-4612-0927-0](https://doi.org/10.1007/978-1-4612-0927-0), §V.1, Proposition 1, (7)–(8).
