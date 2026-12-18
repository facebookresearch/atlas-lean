# Zimm-Stockmayer Radius of Gyration of Branched Gaussian Polymers

For an ideal Gaussian polymer whose bonds form a tree, the mean-square radius of gyration is $b^2/n^2$ times the sum of graph distances over all pairs of beads; for a regular star with $f$ arms the contraction factor relative to a linear chain of equal mass tends to $(3f-2)/f^2$.

Let $T$ be a finite tree with vertex set $\{1,\dots,n\}$, $n\ge 2$, and let $d_T(i,j)$ be the graph distance. Bead positions $R_1,\dots,R_n\in\mathbb{R}^3$ are random with the bond vectors $R_i-R_j$, $\{i,j\}$ an edge of $T$, independent centered isotropic Gaussian vectors with $\langle|R_i-R_j|^2\rangle=b^2$. Let $R_g^2=\frac1n\sum_i|R_i-\bar R|^2$ with $\bar R=\frac1n\sum_iR_i$. Then:

1. (Kramers form)

    $$
    \langle R_g^2\rangle=\frac{b^2}{n^2}\sum_{1\le i<j\le n}d_T(i,j)=\frac{b^2}{n^2}\sum_{e}n_e\,(n-n_e),
    $$

    where $e$ runs over the edges of $T$ and $n_e$, $n-n_e$ are the vertex counts of the two components of $T$ with $e$ removed.

2. For a regular star with $f\ge1$ arms of $m\ge1$ bonds each ($n=fm+1$ beads), the ratio $g_m$ of its $\langle R_g^2\rangle$ to that of a linear chain with the same $n$ is

$$
g_m=\frac{(m+1)\big((3f-2)m+2\big)}{(fm+1)(fm+2)},
$$

and $g_m\to\frac{3f-2}{f^2}$ as $m\to\infty$. In particular $g_m=1$ for $f\in\{1,2\}$.

## Context

The Zimm-Stockmayer contraction factors quantify how branching compacts a polymer coil and are used to detect and measure long-chain branching from light scattering and viscometry. Kramers' theorem reduces the size of any ideal tree polymer to a purely combinatorial quantity, the Wiener index of the tree.

## Depends on

None.

## Proof depends on

None.

## Expansion

The identity $R_g^2=\frac{1}{n^2}\sum_{i<j}|R_i-R_j|^2$ holds for any points, and along the unique tree path from $i$ to $j$ the displacement is a sum of $d_T(i,j)$ independent bond vectors, giving $\langle|R_i-R_j|^2\rangle=b^2d_T(i,j)$. Counting, for each edge, the pairs whose path uses it gives the Kramers form. For the star, the distance sum is $\frac{f}{6}m(m+1)\big((3f-2)m+2\big)$ (center-to-arm, within-arm and between-arm pairs), while a linear chain of $n$ beads has $\sum_{i<j}(j-i)=n(n^2-1)/6$; dividing and using $n^2-1=fm(fm+2)$ gives $g_m$. Prerequisites: the pair form of the radius of gyration, additivity of variances for independent Gaussian bonds, and finite sum identities.

## Sources

- B. H. Zimm and W. H. Stockmayer, The dimensions of chain molecules containing branches and rings, J. Chem. Phys. 17 (1949) 1301-1314, [doi:10.1063/1.1747157](https://doi.org/10.1063/1.1747157)
