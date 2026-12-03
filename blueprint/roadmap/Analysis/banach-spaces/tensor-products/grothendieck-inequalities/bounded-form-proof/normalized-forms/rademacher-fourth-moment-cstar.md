# A fourth-moment estimate for self-adjoint C*-coefficients

For self-adjoint a_1,...,a_n in a complex C*-algebra and independent uniform signs r_i∈{−1,1}, X=sum_i r_i a_i satisfies ||E X⁴||≤3||sum_i a_i²||².

## Proof sketch

Let S=sum_i a_i², $T=sum_{ij}a_i a_j² a_i$ and $C=sum_{ij}a_i a_j a_i a_j$. Sign expansion gives E X⁴=S²+T+C−2sum_i a_i⁴. Here0≤T≤||S||S. Matrix row-column Cauchy–Schwarz bounds ||C|| by ||T||, because the two sums of products xx* and x*x for x_ij=a_i a_j both equal T after relabeling. Since C is self-adjoint, the displayed expression is positive and at most3||S||² times the unit in the unitization. This proves the norm bound.

## Depends on

- [C*-algebra, not necessarily with an identity element](../../../../../operator-algebras/cstar-algebra-structure/cstar-foundations/cstar-algebra.md)

## Proof depends on

- [Finite-corner stable matrix algebras](../../../../../operator-algebras/operator-k-theory/projections-and-k-zero/finite-corner-matrix-algebra.md)

## Sources

- Uffe Haagerup, The Grothendieck inequality for bilinear forms on C*-algebras, Advances in Mathematics 56 (1985), 93–116, DOI 10.1016/0001-8708(85)90026-X; scan of the published original — [source edition](https://www.isibang.ac.in/~soumyashant/misc/collected-works-of-haagerup/1980s/1985_The_Grothendieck_inequality_for_bilinear_forms_on_C-star_algebras.pdf), Proof of Lemma3.5, displayed Rademacher estimate, printed p.106.
