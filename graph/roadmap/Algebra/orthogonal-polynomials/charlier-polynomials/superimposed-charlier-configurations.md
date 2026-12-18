# Superimposed Charlier configurations

Fix integers $k\ge2$ and $N\ge0$. Let $a_i,r_i$ for $1\le i\le k$ and $x_{ij}$ for $1\le i<j\le k$ be independent indeterminates, and write $x_{ji}=x_{ij}$ for $i<j$. A superimposed Charlier configuration on $[N]=\{1,\ldots,N\}$, with $[0]=\varnothing$, consists of pairwise disjoint parts $N_{ij}$ indexed by $1\le i<j\le k$ whose union is $[N]$. Parts may be empty. Set $N_{ji}=N_{ij}$ for $i<j$ and $N_i=\bigcup_{j\ne i}N_{ij}$, where $1\le j\le k$. For each $i$, the configuration also specifies an ordered decomposition $N_i=A_i\sqcup B_i$ and a permutation $\sigma_i$ of $A_i$. Write $H_N$ for the set of these configurations. The weight of $h\in H_N$ is

$$
w(h)=\left(\prod_{i=1}^k a_i^{c(\sigma_i)}r_i^{|B_i|}\right)\prod_{1\le i<j\le k}x_{ij}^{|N_{ij}|}.
$$

Here $c(\sigma_i)$ counts all cycles, including fixed points, and is zero for the empty permutation.

## Depends on

None.

## Proof depends on

None.

## Sources

- Ira M. Gessel and Pallavi Jayawant, "Multilinear generating functions for Charlier polynomials", Journal of Statistical Planning and Inference 140 (2010), 2230–2236, doi:10.1016/j.jspi.2010.01.019; arXiv:0906.1553v1, Definition 2.1, p. 2, §2.1, p. 3, and §3.1, p. 4.
