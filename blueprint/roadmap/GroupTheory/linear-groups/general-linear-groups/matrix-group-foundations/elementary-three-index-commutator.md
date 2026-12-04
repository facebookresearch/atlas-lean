# Three-index elementary commutator formula

For a commutative ring $R$, a finite index type $I$ with decidable equality, pairwise distinct $i,j,k\in I$ and $r,s\in R$, one has $e_{ij}(r)e_{jk}(s)e_{ij}(r)^{-1}e_{jk}(s)^{-1}=e_{ik}(rs)$.

## Proof sketch

Replace inverses by transvections with negative parameters. Multiply $1+rE_{ij}$, $1+sE_{jk}$, $1-rE_{ij}$ and $1-sE_{jk}$. The only surviving cross term is $rsE_{ik}$, because $E_{ij}E_{jk}=E_{ik}$ and the other relevant products vanish when $i,j,k$ are distinct.

## Depends on

- [Elementary transvection in the special-linear group](elementary-special-linear-transvection.md)

## Proof depends on

- [Inverse of an elementary transvection](elementary-transvection-inverse.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), §5, elementary commutator formula preceding (5.1), printed p.101; commutator convention explicit.
