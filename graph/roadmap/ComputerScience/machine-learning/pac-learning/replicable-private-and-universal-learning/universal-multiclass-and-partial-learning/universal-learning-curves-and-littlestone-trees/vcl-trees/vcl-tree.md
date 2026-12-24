# VCL trees

Let $X$ be a set, $H\subseteq\{0,1\}^X$ and $d$ a nonnegative integer or $\infty$.
A **Vapnik–Chervonenkis–Littlestone (VCL) tree** for $H$ of depth $d$ assigns a tuple
$x_u=(x_u^0,\ldots,x_u^k)\in X^{k+1}$ to each node at level $k<d$. The nodes at
this level are indexed by all addresses $u=(u_0,\ldots,u_{k-1})$ with
$u_i\in\{0,1\}^{i+1}$. The root has the empty address. Each node at level $k<d$
has $2^{k+1}$ outgoing edges, one for each binary word of length $k+1$. Taking an
edge appends its label to the address.

For every finite path from the root with labels $y_0,\ldots,y_{m-1}$ and $m\le d$,
there must be some $h\in H$ such that

$$
h(x_u^i)=(y_k)_i \qquad (0\le k<m,\ 0\le i\le k,\ u=(y_0,\ldots,y_{k-1})).
$$

The concept $h$ may depend on the path. The empty path requires $H\ne\varnothing$
even when $d=0$.

## Remarks

Other pages state these related results.

- [Infinite VCL trees](infinite-vcl-tree.md)
- [Shattering a fixed-width VCL tree](fixed-width-vcl-tree.md)
- [The VCL dimension](vcl-dimension.md)
- [Finite VC dimension rules out infinite VCL trees](finite-vc-no-infinite-vcl-tree.md)
- [The VCL dimension is at most the VC dimension](vcl-dimension-le-vc-dimension.md)

For comparison, see [Infinite Littlestone trees](../infinite-littlestone-tree.md).

## Sources

- O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal Learning*, [arXiv:2011.04483v1](https://arxiv.org/pdf/2011.04483v1) (2020), Definition 1.8, p. 6. The authors test paths of length $n+1$ for $0\le n<d$. Testing the empty path as well is the convention here. STOC 2021 edition (not read; unverified).
- O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained Distribution-Dependent Learning Curves*, [COLT 2023](https://proceedings.mlr.press/v195/bousquet23a/bousquet23a.pdf), Definitions 22 and 23, pp. 15–16; [arXiv:2208.14615v2](https://arxiv.org/pdf/2208.14615v2), Definitions 2.12 and 2.13, p. 11, for depth $\infty$ only, under the name infinite strong VCL trees.
