# Excision in relative singular homology

Let $Z\subset A\subset X$ with $\overline{Z}\subset \operatorname{int}_X(A)$.
For every abelian coefficient group $G$, the inclusion of pairs
$(X\setminus Z,A\setminus Z)\to(X,A)$ induces an isomorphism on $H_n(-;G)$
for every $n\geq 0$. The condition on the closure is significant: it
ensures that $X\setminus Z$ and $A$ have interiors that cover $X$.
Every chain subordinate to this cover is a sum of a chain in $A$ and
a chain in $X\setminus Z$.

## Depends on

- [Relative singular homology](../singular-homology/relative-homology.md): form the quotient of singular chains of the two spaces.
- [Singular homology with coefficients](singular-homology-functor.md): use the coefficient group $G$ in the complexes giving the relative groups.

## Proof depends on

- [Small singular chains for a cover](small-singular-chains.md): the inclusion of small chains is a chain homotopy equivalence. Modulo chains in $A$, the small complex is the relative chain complex of $(X\setminus Z,A\setminus Z)$.
- [The long exact homology sequence of a short exact sequence of complexes](../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md): compare the sequences for the small and ordinary complexes to obtain the relative isomorphisms.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, §2.1, Theorem 2.20; §2.2, “Homology with Coefficients”.
