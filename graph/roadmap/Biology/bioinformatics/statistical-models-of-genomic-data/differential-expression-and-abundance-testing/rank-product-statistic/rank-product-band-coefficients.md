# Log polynomial coefficients of the rank product recursion

For natural $n,k,p$ and
real $d$, the pair $(e,P)$ represents $e+xP(\log(x/n^p))$ on band $p$ of level $k$.
For $p\ge k$ it is $(n^k,0)$. Write $I$ for the linear map taking $X^m$ to
$X^{m+1}/(m+1)$. At level $k+1$, let $(a,A)$ be the previous pair on the same band.
On band zero the new pair is

$$((1-d)A(0),\ dA+IA+a).$$

For $1\le p\le k$, let $(b,B)$ be the previous pair on band $p-1$. The new pair is

$$\left((d-1)a+(1-d+n)b,\ dA+\frac{1-d}{n}B+IA-IB+
\frac{a-b}{n^p}+(IB)(\log n)\right).$$

These single-centre rules are derived here. Division by zero gives zero.
