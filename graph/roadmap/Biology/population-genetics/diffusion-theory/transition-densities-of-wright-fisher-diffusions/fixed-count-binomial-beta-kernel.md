# Fixed-count binomial–Beta kernel

Fix $a,b>0$ and a nonnegative integer $n$. For $x\in[0,1]$, define the probability kernel $K_{a,b}^{(n)}$ on the Borel sets of $[0,1]$ by

$$K_{a,b}^{(n)}(x,dy)=\sum_{l=0}^n\binom nl x^l(1-x)^{n-l}\operatorname{Beta}(a+l,b+n-l)(dy).$$

Use $0^0=1$ at the endpoints. Here $\operatorname{Beta}(u,v)$, for $u,v>0$, is the law with Lebesgue density proportional to $y^{u-1}(1-y)^{v-1}$ on $(0,1)$ and no mass at the endpoints. In particular, at $n=0$ the kernel is constant in $x$ and equals $\operatorname{Beta}(a,b)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- O. Papaspiliopoulos, M. Ruggiero and D. Spanò, "Conjugacy properties of time-evolving Dirichlet and gamma random measures", Electronic Journal of Statistics 10 (2016), 3452–3489, doi:10.1214/16-EJS1194, arXiv:1607.02896v2, Section 2.1.2, equation (11), inner sum for two types, and the fixed-sample interpretation following equation (10).
