# Logarithmic minors on a critical stratum

Let a complex stratum $S$ of codimension $c$ pass through a torus point $p$. Take polynomial equations $f_1,\ldots,f_s$ vanishing on the stratum near $p$ whose differentials have common kernel $T_pS$. The rows $(p_j\partial_j f_a(p))_{j=1}^d$ span the logarithmic conormal and have rank $c$. A nonzero complex row $y$ lies in the conormal exactly when adjoining it to these rows makes all minors of size $c+1$ vanish; if $c=d$ there are no such minors. For real $y$ this is the test for stratified criticality.

## Depends on

- [Stratified critical point of logarithmic height](stratified-critical-point-of-logarithmic-height.md)
- [The rank of a matrix is the largest order of a nonzero minor](../../../../../LinearAlgebra/matrix-algebra/rank-of-matrices-and-low-rank-factorizations/rank-of-block-matrices-and-the-fixed-rank-locus/rank-is-the-largest-order-of-a-nonzero-minor.md)

## Proof depends on

- [A linear form vanishing on the common kernel of finitely many linear forms lies in their span](../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/form-vanishing-on-common-kernel-lies-in-span.md)
- [Rank–nullity theorem](../../../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Proof outline

Following the source: the rows are the logarithmic gradients $(z_1\partial_1 f_a, \ldots, z_d\partial_d f_a)$ at $z = p$, and their common kernel is the image of $T_pS$ under $v\mapsto(v_j/p_j)_j$, a subspace of codimension $c$. So the rows have rank $c$, and a row vanishing on that image is a combination of them, which makes their span the logarithmic conormal. A row $y$ lies in this span exactly when the matrix obtained by adjoining it still has rank $c$, that is, when all its minors of size $c+1$ vanish.

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), §7.3, logarithmic gradient (7.12) and the span of logarithmic gradients, printed pp. 214–215; §8.2.2, the conormal calculation, (8.3) and Remark 8.12, printed pp. 244–245; §7.5.1, the relation with directions in complex projective space, printed p. 230; §8.2.3, the minors of $M(z, y)$ in (8.3) with the direction $y$ left as variables, printed pp. 249–250. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
