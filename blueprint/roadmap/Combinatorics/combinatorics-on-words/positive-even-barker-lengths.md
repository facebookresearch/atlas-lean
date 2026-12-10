# Possible positive even Barker lengths

**Target statement.** Let $n>0$ be even and $h_0,\ldots,h_{n-1}\in\{-1,1\}$ be integers. If $\left|\sum_{j=0}^{n-k-1}h_jh_{j+k}\right|\le1$ for each $0<k<n$, then $n=2$ or $n=4$. Products in this hypothesis do not wrap around the ends. No classification of odd lengths is included.

The reduction below shows that an even Barker sequence of length $n>2$ gives a real circulant Hadamard matrix of order $n$. It does not by itself exclude $n>4$.

## Depends on

- Finite sign sequences and aperiodic (non-wrapping) autocorrelation.

## Proof depends on

- For the exclusion of $n>4$ only: the necessary direction of the [classification of real circulant Hadamard orders](../../LinearAlgebra/special-matrices/hadamard-matrices/circulant-hadamard-orders.md), for a matrix that is circulant in its entirety.

## Expansion

**From a line to a cycle.** Write $C(k)=\sum_{j=0}^{n-k-1}h_jh_{j+k}$ for the aperiodic correlation, $1\le k<n$. On the cycle, write $[a]$ for the residue of $a$ in $\{0,\ldots,n-1\}$ and set $P(k)=\sum_{j=0}^{n-1}h_jh_{[j+k]}$. In particular, $P(0)=\sum_j h_j^2=n$. For $1\le k<n$, the terms with $j<n-k$ give $C(k)$. In the remaining terms put $j=n-k+t$, so $0\le t<k$ and $[j+k]=t$. Thus

$$
P(k)=C(k)+\sum_{t=0}^{k-1}h_{n-k+t}h_t=C(k)+C(n-k).
$$

At $k=n/2$ the two index ranges are still disjoint: they give equal sums, so $P(n/2)=2C(n/2)$. At every nonzero residue the Barker bounds give $|P(k)|\le2$.

**Why the off-peak correlations vanish when $n>2$.** Each of the $n-k$ terms in $C(k)$ is odd, so $C(k)\equiv n-k\pmod 2$. For a positive even lag $k<n$, both $k$ and $n-k$ are even. Hence $C(k)$ and $C(n-k)$ are even integers of absolute value at most one: both are zero.

For any shift $k$, let $d_k$ count the indices with $h_j\ne h_{[j+k]}$. The shift permutes the signs, so

$$
(-1)^{d_k}=\prod_{j=0}^{n-1}h_jh_{[j+k]}=\left(\prod_{j=0}^{n-1}h_j\right)^2=1.
$$

Thus $d_k$ is even and $P(k)=n-2d_k\equiv n\pmod 4$. If $n>2$, then $2$ is a proper even lag: the split gives $P(2)=0$, and the congruence gives $4\mid n$. Now *every* nonzero residue has $P(k)$ divisible by four and $|P(k)|\le2$, so $P(k)=0$.

**The whole circulant matrix.** Still assuming $n>2$, index rows and columns by $\mathbb Z/n\mathbb Z$ and set $H_{ij}=h_{[j-i]}$, viewing each integer sign as a real number. In the inner product of rows $i$ and $\ell$, put $t=[j-i]$. As $j$ runs over the columns, $t$ runs over every residue once, and $[j-\ell]=[t+i-\ell]$. Therefore

$$
(HH^{\mathsf T})_{i\ell}=\sum_{t=0}^{n-1}h_t h_{[t+i-\ell]}=P(i-\ell)
=\begin{cases}n&i=\ell,\\0&i\ne\ell.\end{cases}
$$

This proves $HH^{\mathsf T}=nI_n$ over $\mathbb R$. The formula for $H_{ij}$ holds for **all** rows and columns, not just the submatrix left after deleting the first row and column, as in `hasCirculantCore`.

There is also a necessary square-order condition. For each $j$, as $k$ runs over a full cycle, $[j+k]$ takes every value once. Since only $P(0)$ survives,

$$
n=\sum_{k=0}^{n-1}P(k)=\sum_{j=0}^{n-1}h_j\sum_{k=0}^{n-1}h_{[j+k]}=\left(\sum_{j=0}^{n-1}h_j\right)^2.
$$

**What remains conditional.** If every positive order admitting a fully circulant real Hadamard matrix is $1$ or $4$, the matrix just constructed forces $n=4$ whenever $n>2$. Only this implication about orders is needed, not its converse. Neither orthogonality nor the square-order condition proves it. Without an independent justification for that premise, the exclusion of even Barker lengths above four does not follow from this argument.

**Witnesses.** At $n=2$, the word $(1,1)$ has just $C(1)=1$. Here shift $2$ is shift $0$ on the cycle, so $P(2)=P(0)=2$, not zero. At $n=4$, take the word $(1,1,1,-1)$ in the order displayed. Its three aperiodic correlations are $C(1)=1+1-1=1$, $C(2)=1-1=0$, and $C(3)=-1$. Both witnesses satisfy all the required bounds without the order-classification premise.

## Sources

- OpenAI, [comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EvenBarker.lean#L21-L24) and [its definitions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EvenBarker.lean). The citation identifies the target statement; it is not used as a proof of the order classification.
