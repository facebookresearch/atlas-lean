# Exactness after epimorphic refinement

Let $K$ be a complex in an abelian category and fix a degree $j$. Set $i=c.\mathrm{prev}(j)$ and $k=c.\mathrm{next}(j)$ for its shape $c$. If there is no incoming or outgoing edge, the corresponding index defaults to $j$ and that differential is zero; the criterion still applies. It is exact at $j$ exactly when every arrow $x:T\to K_j$ killed by $d_{jk}$ admits an epimorphism $e:T'\to T$ and a map $y:T'\to K_i$ with $xe=d_{ij}y$.

## Idea

There need not be a lift on the original test object. Allowing a cover by an epimorphism is the categorical replacement for choosing preimages of elements.

## Statements

- [Exactness after epimorphic refinement — statement](statement.md) (`HomologicalComplex.exactAt_iff_exact_up_to_refinements`)
