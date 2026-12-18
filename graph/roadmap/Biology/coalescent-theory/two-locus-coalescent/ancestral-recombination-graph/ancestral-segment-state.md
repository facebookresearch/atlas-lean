# Ancestral segment state in Hudson’s algorithm

Let $m\ge 2$ and $n\ge 2$ be integers. The sites are $0,\ldots,m-1$, and the sampled nodes have labels $1,\ldots,n$. A segment $(\ell,r,u)$, with integer endpoints $0\le\ell<r\le m$ and positive integer node label $u$, associates each site $x$ with $\ell\le x<r$ to node $u$. An extant ancestor is a nonempty finite set of segments with pairwise disjoint intervals. It carries a site if one of its segments contains that site. The ancestry state consists of the finite set $P$ of extant ancestors, the nonnegative backward time $t$, and the next unused node label $w$. Initially $t=0$, $w=n+1$, and for each $u\in\{1,\ldots,n\}$ there is one ancestor with the single segment $(0,m,u)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Kelleher, A. M. Etheridge and G. McVean, “Efficient Coalescent Simulation and Genealogical Analysis for Large Sample Sizes,” PLoS Computational Biology 12 (2016), e1004842, doi:10.1371/journal.pcbi.1004842, “Efficient coalescent simulation,” subsection “Hudson’s algorithm with sparse trees,” p. 5.
