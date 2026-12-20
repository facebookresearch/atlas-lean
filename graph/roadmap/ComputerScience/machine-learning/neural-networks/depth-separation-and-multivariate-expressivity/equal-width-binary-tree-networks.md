# Equal-width binary-tree networks

Fix integers $k,M\ge 1$, put $n=2^k$, and fix an infinitely differentiable nonpolynomial activation $\sigma:\mathbb R\to\mathbb R$. Fix a finite rooted tree with two ordered children at each internal vertex, all leaves at distance $k$ edges from the root, and a specified bijection from its leaves to $\{1,\ldots,n\}$. An equal-width binary-tree network representation of width $M$ assigns to each internal vertex a choice of coefficients for an $M$-summand formula in $S_{M,2}(\sigma)$. The realized function $F:\mathbb R^n\to\mathbb R$ places $x_i$ at the leaf labeled $i$ for input $x=(x_1,\ldots,x_n)$, evaluates each internal formula on its two children's values in their specified order, and returns the root value. The hidden-unit count of the representation is the sum of the numbers of summands in the internal formulas, including summands with zero output coefficient.

## Depends on

- [Shallow ridge-network class with a fixed number of units](shallow-ridge-network-class.md)

## Proof depends on

None.

## Sources

- T. Poggio, H. Mhaskar, L. Rosasco, B. Miranda, and Q. Liao, “Why and when can deep-but not shallow-networks avoid the curse of dimensionality: a review,” International Journal of Automation and Computing 14(5) (2017), 503–519, doi:10.1007/s11633-017-1054-2, Section 3.2 and Figure 1(b), binary-tree architecture; Section 3.4, Theorem 2, activation hypothesis.
