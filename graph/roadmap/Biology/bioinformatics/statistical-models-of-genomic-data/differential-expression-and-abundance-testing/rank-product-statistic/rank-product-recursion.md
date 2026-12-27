# Unified rank product recursion

For a natural rank limit $n$ and a real weight $d$,
start with $G_0(x)=\mathbf 1[x\ge 1]$. For natural $k$, set $G_{k+1}(x)=0$ below $1$ and
otherwise set

$$G_{k+1}(x)=d G_k(x)+(1-d)G_k(\max(1,x/n))+\int_1^{\min(x,n)}G_k(x/r)\,dr.$$

The intended weights are $1$ and $0$. The latter uses a clamped argument and need not give a
lower bound on the count. Division by zero gives zero and integrals are oriented.

## Sources

- [T. Heskes, R. Eisinga and R. Breitling, *A fast algorithm for determining bounds and accurate approximate p-values of the rank product statistic for replicate experiments*, BMC Bioinformatics 15 (2014) 367 (Eqs (4)–(5)) (not read; unverified)](<https://doi.org/10.1186/s12859-014-0367-1>).
