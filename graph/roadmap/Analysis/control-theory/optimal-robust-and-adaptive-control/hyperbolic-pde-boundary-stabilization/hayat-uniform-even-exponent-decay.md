# Uniform weighted decay for smooth hyperbolic trajectories

Let $L>0$, let $n\ge 1$ be an integer, and let $U\subset\mathbb R^n$ be an open neighborhood of $0$. Let $A:U\times[0,L]\to\mathbb R^{n\times n}$ and $B:U\times[0,L]\to\mathbb R^n$ be $C^2$, with $B(0,x)=0$. Assume $A(0,x)=\operatorname{diag}(\Lambda_1(x),\dots,\Lambda_n(x))$, with real, nonzero, pairwise distinct entries at each $x$. Let $E:U\times[0,L]\to\mathbb R^{n\times n}$ be $C^2$ and invertible at every point, with $E(0,x)=I_n$ and $E(v,x)A(v,x)E(v,x)^{-1}$ diagonal. For $1\le i\le n$, let $s_i$ be the constant sign of $\Lambda_i$, and let $d_i=L$ for $s_i=1$ and $d_i=0$ for $s_i=-1$. Let $G$ be a $C^2$ map from a neighborhood of $0$ in $\mathbb R^n$ to $\mathbb R^n$ with $G(0)=0$. Suppose the same family of positive $C^1$ weights $P_i$ on $[0,L]$ satisfies both the interior weight condition for $A,B$ and the weighted endpoint condition for $G$ with these speeds.

Then there exist positive $C^1$ weights $f_i$ on $[0,L]$, constants $\mu,\eta>0$, and a positive even integer $q_0$, all fixed independently of the trajectory and of the exponent. Set $a_i(x)=\sqrt{f_i(x)}e^{-\mu s_i x}$ and $\alpha_0=\tfrac12\min_{1\le i\le n,\,x\in[0,L]}|\Lambda_i(x)|$. For a continuous profile $v$ set $\|v\|_0=\max_{1\le i\le n,\,x\in[0,L]}|v_i(x)|$ and, for a $C^1$ profile, $\|v\|_{C^1}=\|v\|_0+\|\partial_xv\|_0$. For any $T>0$, let $u:[0,T]\times[0,L]\to U$ be a $C^2$ solution of $\partial_tu+A(u,x)\partial_xu+B(u,x)=0$ with $(u_i(t,L-d_i))_{i=1}^n=G((u_i(t,d_i))_{i=1}^n)$ and $\sup_{0\le t\le T}\|u(t,\cdot)\|_{C^1}\le\eta$. For each even integer $q\ge q_0$, define

$$
W_q(t)=\left(\int_0^L\sum_{i=1}^n|a_i(x)u_i(t,x)|^q\,dx\right)^{1/q}+\left(\int_0^L\sum_{i=1}^n|a_i(x)(E(u(t,x),x)\partial_tu(t,x))_i|^q\,dx\right)^{1/q}.
$$

For every such $q$ and all $0\le t'\le t\le T$, one has $W_q(t)\le e^{-\mu\alpha_0(t-t')/4}W_q(t')$.

## Depends on

- [One-dimensional quasilinear hyperbolic balance law on a bounded interval](one-dimensional-quasilinear-hyperbolic-balance-law.md)
- [Hayat’s interior inequality for positive characteristic weights](hayat-interior-weight-inequality.md)
- [Hayat’s endpoint condition for weighted boundary feedback](hayat-endpoint-weight-condition.md)

## Proof depends on

None.

## Sources

- A. Hayat, "Boundary stability of 1-D nonlinear inhomogeneous hyperbolic systems for the C¹ norm", SIAM Journal on Control and Optimization 57 (2019), 3603–3638, doi:10.1137/17M1150803; arXiv:1801.02353v2, equations (2.8)–(2.9), Section 4, equations (4.19), (4.25), (4.30)–(4.56) and (4.58)–(4.61), and Appendix A.1.
