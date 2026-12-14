# Series of primitive cycles by length division

A primitive cycle of $\ell$ components has exactly $\ell$ linear representations, all primitive, and every [primitive](primitive-sequences-and-cycles.md) list of $\ell$ components represents one of them. So the marked series $PC$ of the primitive cycles is obtained from the marked series $PS$ of the [primitive lists](primitive-sequence-series-by-moebius-inversion.md) by dividing each coefficient by the number of components it records, which is the exponent of the mark $u$:

$$PC = \int_0^u PS(t,v)\,\frac{dv}{v} = \sum_{k\ge1}\frac{\mu(k)}{k}\Bigl[-\log\bigl(1-u^kA_k\bigr)\Bigr].$$

Here $-\log(1-Z)$ means $\sum_{j\ge1}Z^j/j$ for $Z\in tR[[t]]$, and the term-by-term integration divides the coefficient of $u^{jk}$ in $\mu(k)(u^kA_k)^j$ by $jk$. Setting $u=1$ afterwards forgets the number of components.

## Depends on

- [Primitive sequences and primitive cycles](primitive-sequences-and-cycles.md)
- [Series of primitive sequences by Möbius inversion](primitive-sequence-series-by-moebius-inversion.md)

## Proof depends on

- [Series of primitive sequences by Möbius inversion](primitive-sequence-series-by-moebius-inversion.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, p. 730](https://ac.cs.princeton.edu/home/AC.pdf): "There is an exact one-to-$\ell$ correspondence between primitive $\ell$-cycles and primitive $\ell$-sequences", with the displayed transformation $u\mapsto\frac1u$ and its term-wise integration.
