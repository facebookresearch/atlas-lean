# A separated root cluster passes the unaccelerated test

Let $F\in\mathbb C[X]$ have degree $n\ge 2$ and leading coefficient $a_n$ with $1/4<|a_n|\le 1$. Let $m\in\mathbb C$, $r>0$, and $k$ be an integer with $0\le k\le n$. Write $\Delta=\{z\in\mathbb C:|z-m|<r\}$, and for $t>0$ write $t\Delta$ for the open disk with center $m$ and radius $tr$.

Suppose $\Delta$ is $(1/(16n),16n^4)$-isolating for $k$ roots of $F$: the open disks $(1/(16n))\Delta$ and $(16n^4)\Delta$ contain the same $k$ roots, counted with multiplicity. Then $T_k(\Delta,3/2,F)$ holds. Explicitly, if $F(m+rX)=\sum_{i=0}^n b_iX^i$, then

$$
|b_k|>\frac32\sum_{\substack{0\le i\le n\\i\ne k}}|b_i|.
$$

The two scaled radii specify the separation hypothesis; the coefficient comparison uses the original radius $r$.

## Depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)
- [The strict coefficient test on a disk](coefficient-test.md)

## Proof depends on

- [Two concentric disks isolating a root cluster](isolating-disks.md)
- [Moving the coefficient test to the unit disk](unit-disk-test.md)
- [The inner root factor is close to its leading monomial](inner-root-factor-coefficient-bound.md)
- [The outer root factor is close to its constant term](outer-root-factor-coefficient-bound.md)

## Proof

List the roots of $F$, with multiplicity, as $z_1,\ldots,z_n$, with the $k$ inner roots first. Set $u_j=(z_j-m)/r$ for $1\le j\le n$. Thus $|u_j|<1/(16n)$ for $j\le k$ and $|u_j|\ge 16n^4$ for $j>k$, including roots on the boundary of the larger disk. Define

$$
A(X)=\prod_{j=1}^k(X-u_j),\qquad B(X)=\prod_{j=k+1}^n(1-X/u_j).
$$

An empty product is $1$. The shifted and scaled polynomial is $F(m+rX)=C A(X)B(X)$, where $C=a_nr^n\prod_{j=k+1}^n(-u_j)\ne 0$. Multiplication by $C$ scales all coefficient moduli by the same positive factor, so it suffices to test $AB$.

For a polynomial $P$, write $\|P\|_1$ for the sum of the moduli of its coefficients. The triangle inequality applied to coefficient convolution gives $\|PQ\|_1\le\|P\|_1\|Q\|_1$ for polynomials $P,Q$. Since $B$ has constant term $1$, we have $\|B\|_1=1+\|B-1\|_1$. From $AB-X^k=(A-X^k)B+X^k(B-1)$ and the two factor estimates,

$$
\begin{aligned}
\|AB-X^k\|_1
&\le \|A-X^k\|_1\|B\|_1+\|B-1\|_1\\
&\le \left(1+\frac1{16n}\right)^k\left(1+\frac1{16n^4}\right)^{n-k}-1\\
&\le \left(1+\frac1{16n}\right)^n-1
\le \sum_{j=1}^n 16^{-j}<\frac1{15}.
\end{aligned}
$$

The penultimate inequality follows by binomial expansion and $\binom{n}{j}\le n^j$. If $h_i$ is the coefficient of $X^i$ in $AB$, this bound gives $|h_k-1|<1/15$ and bounds the combined coefficient mass below and above index $k$ by $\sum_{i\ne k}|h_i|<1/15$. In particular $|h_k|>14/15$, which is strictly larger than $3/2$ times that combined mass. The same inequality holds for the coefficients of $F(m+rX)$.

## Remarks

The cited arXiv version is a preprint. It obtains Corollary 1 by applying Theorem 2 to the smaller disk $(1/(16n))\Delta$, with $K=3/2$, $c_1=16$, $c_2=64$, and outer-to-inner radius ratio $\lambda=256n^5$. The test disk in that application is the smaller disk dilated by $c_1n$, namely $\Delta$. The proof above instead bounds the coefficients directly from the two root factors.

## Sources

- R. Becker, M. Sagraloff, V. Sharma, and C. Yap, [*A Near-Optimal Subdivision Algorithm for Complex Root Isolation based on the Pellet Test and Newton Iteration*](https://arxiv.org/html/1509.06231v4), arXiv:1509.06231v4 (2016), §1.1, equation (1), p. 4; §3.1, Definition 1, equations (3)–(4), and Theorem 2 and Corollary 1, p. 13.
