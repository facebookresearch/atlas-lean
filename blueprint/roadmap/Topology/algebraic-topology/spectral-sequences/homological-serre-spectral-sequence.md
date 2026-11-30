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

- [Relative singular homology](../singular-homology/relative-homology.md)
- [Homology with local coefficients](../homology-and-cohomology/homology-with-local-coefficients.md)
- [Serre fibrations](../homotopy-and-cw-complexes/serre-fibration.md)
- [Pages and indexing](pages-and-indexing.md): the homological bidegrees determine which base and fibre groups can interact.
- [Convergence and extensions](convergence-and-extensions.md): the limiting page gives the graded pieces of the homology of the total space.
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md): the coefficient of each cellular summand and its action along the boundary come from the fibration.
- [Singular homology](../singular-homology/README.md): the first page is relative singular homology and the abutment is the singular homology of $E$.
- [CW complexes](../homotopy-and-cw-complexes/cw-complex.md): the base skeleta and their characteristic cells give the stages and their successive pairs.

## Proof depends on

- [Exact couples](exact-couples.md): the long exact sequences of consecutive stages assemble the first page and its connecting maps.
- [Long exact sequence of a pair](../singular-homology/homology-long-exact-sequence-pair.md): its connecting homomorphism followed by the preceding relative quotient map realizes the first differential.

## Sources

- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.1, Theorem 1.3 and “Local Coefficients,” for the theorem and the skeletal construction.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.007), second edition, for the Leray–Serre construction and edge homomorphisms.
