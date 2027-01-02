# Hayat’s interior inequality for positive characteristic weights

Let $L>0$ and let $n\ge 1$ be an integer. Write a quasilinear balance law near $u=0$ on $[0,L]$ as $\partial_tu+A(u,x)\partial_xu+B(u,x)=0$, with $A$ and $B$ of class $C^1$, $B(0,x)=0$, and $A(0,x)=\operatorname{diag}(\Lambda_1(x),\dots,\Lambda_n(x))$. Assume that the $\Lambda_i(x)$ are real, nonzero, and pairwise distinct at each $x$. Write $M_{ik}(x)=\partial B_i/\partial u_k(0,x)$. A family $P_i\in C^1([0,L];(0,\infty))$, $1\le i\le n$, satisfies the interior weight condition if, for every $x\in[0,L]$ and every $1\le i\le n$,

$$
\Lambda_i(x)P_i'(x)\le 2M_{ii}(x)P_i(x)-2\sum_{\substack{1\le k\le n\\k\ne i}}|M_{ik}(x)|\frac{P_i(x)^{3/2}}{\sqrt{P_k(x)}}.
$$

The sum is zero when $n=1$. In the convention $\partial_tu+A(u,x)\partial_xu=F(x,u)$, the matrix in this inequality is $M(x)=-D_uF(x,0)$.

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Proof depends on

None.

## Sources

- A. Hayat, "Boundary stability of 1-D nonlinear inhomogeneous hyperbolic systems for the C¹ norm", SIAM Journal on Control and Optimization 57 (2019), 3603–3638, doi:10.1137/17M1150803; arXiv:1801.02353v2, equation (2.7) and Theorem 3.1, equation (3.1).
