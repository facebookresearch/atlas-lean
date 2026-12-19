# Balk-Diewert axiomatic characterization of Tornqvist

Among log-change price indexes whose weight on each good depends only on that good's two expenditure shares, the Törnqvist index is the unique one satisfying proportionality, time reversal and zero weight for goods with no expenditure in either period.

**Setting.** Let $N\ge 3$ and let $w:[0,1]^2\to\mathbb{R}$ be continuous. The associated log-change index is

$$
\ln P_w(p^0,p^1,q^0,q^1)=\sum_{n=1}^N w(s_n^0,s_n^1)\ln\frac{p_n^1}{p_n^0},
$$

for $p^t\in\mathbb{R}^N_{++}$, $q^t\in\mathbb{R}^N_+\setminus\{0\}$. The axioms are: (A1) proportionality, $P_w(p,\mu p,q^0,q^1)=\mu$; (A2) time reversal, $P_w(p^1,p^0,q^1,q^0)\,P_w(p^0,p^1,q^0,q^1)=1$; (A3) $w(0,0)=0$.

**Theorem (Balk and Diewert 2001).** $P_w$ satisfies (A1)–(A3) if and only if

$$
w(a,b)=\tfrac12(a+b)\qquad\text{for all }(a,b)\in[0,1]^2,
$$

that is, $P_w$ is the Törnqvist index.

## Expansion

- (A1) with free quantities gives $\sum_n w(a_n,b_n)=1$ for all share vectors $a,b$ in the simplex.
- Comparing two share configurations that differ by merging two goods (possible since $N\ge 3$) yields Cauchy's equation for $w-w(0,0)$; continuity makes $w$ affine, $w(a,b)=\alpha a+\beta b+\gamma$.
- (A3) gives $\gamma=0$, so $\alpha+\beta=1$; (A2), applied with a price change in one good only, gives $w(a,b)=w(b,a)$, so $\alpha=\beta=1/2$.
- Conversely the Törnqvist index satisfies all three axioms.

## Depends on

- [Bilateral index number formulas](bilateral-index-formulas.md)

## Proof depends on

None.

## Sources

- [Balk and Diewert (2001), A characterization of the Törnqvist price index, Economics Letters 72, 279–281](https://doi.org/10.1016/s0165-1765(01)00441-4)
