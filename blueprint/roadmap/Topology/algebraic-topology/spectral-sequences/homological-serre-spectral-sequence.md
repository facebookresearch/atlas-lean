# Homological Leray–Serre spectral sequence

Let $F\to E\xrightarrow{p}B$ be a Serre fibration with nonempty fibre over a path connected CW base, and let $R$ be a commutative coefficient ring. Its first-quadrant homological spectral sequence has

$$
E^2_{s,t}=H_s(B;\mathcal H_t(F;R))\quad\Longrightarrow\quad H_{s+t}(E;R),
\qquad
d_r\colon E^r_{s,t}\longrightarrow E^r_{s-r,t+r-1}.
$$

The geometric filtration uses the inverse images $p^{-1}(B^{(s)})$ of the base skeleta. Writing $E_s=p^{-1}(B^{(s)})$ and $E_{-1}=\varnothing$, the first page is $E^1_{s,t}=H_{s+t}(E_s,E_{s-1};R)$. With oriented characteristic cells, its summands are the shifted homology groups of fibres over their centres. The first differential is the cellular boundary with the fibre monodromy included. Taking its homology gives the displayed $E^2$ page. With trivial monodromy the coefficients can be taken constant; the general theorem uses the local system.

In total degree $n$, the limiting entry at $(s,n-s)$ is the quotient of the image filtration on $H_n(E;R)$ at consecutive skeleta. The edge from fibre homology is induced by the inclusion of a fibre and factors through its coinvariants under monodromy. If the fibre is path connected, $\mathcal H_0(F;R)$ is constant with value $R$, and the opposite edge is induced by $p_*$ to base homology. These statements describe the edge maps and their possible images; they do not assert that both edges are isomorphisms.

## Depends on

- [Relative singular homology](../homology-cohomology/singular-homology/relative-homology.md)
- [Homology with local coefficients](../homology-cohomology/homology-with-local-coefficients.md)
- [Serre fibrations](../homotopy-theory/serre-fibration.md)
- [Spectral sequence pages and indexing](../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md): the homological bidegrees determine which base and fibre groups can interact.
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md): the limiting page gives the graded pieces of the homology of the total space.
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md): the coefficient of each cellular summand and its action along the boundary come from the fibration.
- [Singular homology with coefficients](../homology-cohomology/singular-homology-functor.md): the abutment and the fibre homology use ordinary singular homology with coefficients in $R$.
- [CW complexes](../homotopy-theory/cw-complex.md): the base skeleta and their characteristic cells give the stages and their successive pairs.

## Proof depends on

- [Exact couples](../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md): the long exact sequences of consecutive stages assemble the first page and its connecting maps.
- [Long exact sequence of a pair in singular homology](../homology-cohomology/singular-homology/homology-long-exact-sequence-pair.md): the lift-and-boundary formula, applied with coefficients in $R$, defines the connecting map for each skeletal pair.
- [Excision in relative singular homology](../homology-cohomology/excision.md): it separates the relative groups into the contributions over individual cells.

## Expansion

Separate the calculation of the homology of a skeletal pair over a
single characteristic disk. Use homotopy lifting and the exact
sequences of triples in the disk pullback to identify this relative
group with a shifted fibre group. Identify the first differential
with the cellular boundary of the base, including transport on the
local coefficients. Prove convergence by the vanishing between
consecutive filtration stages above the total degree, and identify
the two edge maps by the maps of filtered spaces.

## Sources

- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, Theorem 1.3 and “Local Coefficients,” for the theorem and the skeletal construction.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.007), second edition, for the Leray–Serre construction and edge homomorphisms.
