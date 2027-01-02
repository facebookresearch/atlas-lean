# Finite triangular laws converge to the limiting triangular law

For each positive integer $N$, let $\mathrm{TRI}(N,1/N)$ be the [finite-parameter triangular law](single-parameter-auctions/is-finite-triangular-law-with.md) with top value $N$ and top-atom probability $1/N$. Its cumulative distribution function is

$$
F_N(x)=\frac{(1-1/N)\,x}{(1-1/N)\,x+1}\quad(0\le x<N),
$$

with $F_N(x)=0$ for $x<0$ and $F_N(x)=1$ for $x\ge N$. As $N\to\infty$, these laws converge weakly to the [limiting triangular law](simple-versus-optimal-mechanisms/concrete-regular-laws/equal-revenue-law.md) $\mathrm{TRI}(\infty)$, whose cumulative distribution function is $x/(x+1)$ for $x\ge 0$ and $0$ for $x<0$.

## Depends on

- [Finite-parameter triangular law with given top value and top probability](single-parameter-auctions/is-finite-triangular-law-with.md)
- [The limiting triangular law TRI(∞)](simple-versus-optimal-mechanisms/concrete-regular-laws/equal-revenue-law.md)

## Proof depends on

None.

## Sources

- Yaonan Jin, Pinyan Lu, Zhihao Gavin Tang and Tao Xiao, *Tight Revenue Gaps among Simple Mechanisms*, SIAM Journal on Computing, doi:10.1137/19M126178X; arXiv:1804.00480v2 (2020), §2.1, p. 5.
