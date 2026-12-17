# Passage from uniform weighted norm decay to C¹ decay

Let $L>0$, let $n\ge 1$ be an integer, and let $U\subset\mathbb R^n$ be an open neighborhood of $0$. Let $A:U\times[0,L]\to\mathbb R^{n\times n}$ and $B:U\times[0,L]\to\mathbb R^n$ be $C^1$, with $B(0,x)=0$ and $A(0,x)$ diagonal with real, nonzero, pairwise distinct entries for every $x$. Let $E:U\times[0,L]\to\mathbb R^{n\times n}$ be a continuous invertible matrix field with $E(0,x)=I_n$ and $E(v,x)A(v,x)E(v,x)^{-1}$ diagonal. For $1\le i\le n$, let $a_i:[0,L]\to(0,\infty)$ be continuous weights. For a continuous profile $v:[0,L]\to\mathbb R^n$, put $\|v\|_0=\max_{1\le i\le n,\,x\in[0,L]}|v_i(x)|$, and for a $C^1$ profile put $\|v\|_{C^1}=\|v\|_0+\|\partial_xv\|_0$.

For fixed coefficients and weights there exist $r>0$ and $C_*>0$ with the following property. Let $T>0$ and let $u:[0,T]\times[0,L]\to U$ be a $C^1$ solution of $\partial_tu+A(u,x)\partial_xu+B(u,x)=0$ satisfying $\sup_{0\le t\le T}\|u(t,\cdot)\|_0\le r$. For each positive even integer $q$, set

$$
W_q(t)=\left(\int_0^L\sum_{i=1}^n|a_i(x)u_i(t,x)|^q\,dx\right)^{1/q}+\left(\int_0^L\sum_{i=1}^n|a_i(x)(E(u(t,x),x)\partial_tu(t,x))_i|^q\,dx\right)^{1/q}.
$$

Suppose that for some $\gamma>0$ and positive even integer $q_0$, every even $q\ge q_0$ satisfies $W_q(t)\le e^{-\gamma(t-t')}W_q(t')$ for all $0\le t'\le t\le T$. Then

$$
\|u(t,\cdot)\|_{C^1}\le C_*e^{-\gamma(t-t')}\|u(t',\cdot)\|_{C^1},\qquad 0\le t'\le t\le T.
$$

The limit of $W_q(t)$ is the sum of the two corresponding weighted spatial component maxima. The balance law and uniform bounds on $A$, $A^{-1}$, $E$, and $E^{-1}$ near zero compare this sum above and below with $\|u(t,\cdot)\|_{C^1}$. This comparison uses no second spatial derivative.

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)

## Proof depends on

None.

## Sources

- A. Hayat, "Boundary stability of 1-D nonlinear inhomogeneous hyperbolic systems for the C¹ norm", SIAM Journal on Control and Optimization 57 (2019), 3603–3638, doi:10.1137/17M1150803; arXiv:1801.02353v2, Proposition 2.1, equations (2.18)–(2.23), and Section 4, equations (4.19), (4.53), (4.57), and (4.61)–(4.63).
