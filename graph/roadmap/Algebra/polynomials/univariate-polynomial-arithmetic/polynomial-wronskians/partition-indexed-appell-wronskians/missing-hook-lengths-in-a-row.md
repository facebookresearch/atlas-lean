# Missing hook lengths in a row of a partition

Let $\lambda_1\ge\cdots\ge\lambda_r>0$ be the parts of a nonempty partition, and set $d_i=\lambda_i+r-i$. Use one-based indices and let $h(i,j)$ be the hook length in row $i$, column $j$. For each $1\le i\le r$ the hook lengths in row $i$ occur without repetition and satisfy

$$
\{h(i,j):1\le j\le\lambda_i\}
=\{1,\ldots,d_i\}\setminus\{d_i-d_k:i<k\le r\}.
$$

Consequently the product $H(\lambda)$ of all hook lengths satisfies

$$
H(\lambda)\prod_{1\le i<k\le r}(d_i-d_k)=\prod_{i=1}^r d_i!.
$$

## Depends on

- [Young's lattice](../../../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md): the diagram of a partition.
- [Hook length of a cell](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/hook-length.md): shift both indices by one to use rows and columns starting at one.

## Proof depends on

- [Hook lengths are positive](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/hook-length-pos.md)
- Row lengths and column heights of a Young diagram are weakly decreasing.

## Expansion

Check the source for the degree-vector convention. Compare a proposed missing value with the hook at a cell according to whether the lower row reaches that column.

## Sources

- Niels Bonneux, Zachary Hamaker, John Stembridge and Marco Stevens, *Wronskian Appell polynomials and symmetric functions*, DOI 10.1016/j.aam.2019.101932.
