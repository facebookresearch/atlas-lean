# Hölder bound on the mollified Euler–Reynolds stress

Let $T>0$, $M>0$, $0<\alpha<1$, $0<\beta<1/3$, $1<b<(1-\beta)/(2\beta)$, and $a>1$. For integers $j\ge 0$ set $\lambda_j=2\pi\lceil a^{b^j}\rceil$ and $\delta_j=\lambda_j^{-2\beta}$, where $\lceil s\rceil$ is the least integer not smaller than $s$. Fix an integer $q\ge 0$. Let $(v_q,p_q,\mathring R_q)$ be a smooth Euler–Reynolds triple on $\mathbb T^3\times[0,T]$, with $\mathbb T^3=\mathbb R^3/\mathbb Z^3$, symmetric trace-free stress, $\|\mathring R_q\|_0\le\delta_{q+1}\lambda_q^{-3\alpha}$, and $\|v_q\|_1\le M\delta_q^{1/2}\lambda_q$. Here $\|f\|_m$ sums, over orders $0$ through $m$, the maximum supremum norm of the spatial derivatives of that order, uniformly in time. For an integer $m\ge 0$, $\|f\|_{m+\alpha}$ adds the largest spatial $\alpha$-Hölder seminorm of an order-$m$ derivative, taken at equal times using torus distance.

Set $\ell=\delta_{q+1}^{1/2}/(\delta_q^{1/2}\lambda_q^{1+3\alpha/2})$ and assume $\lambda_q^{-3/2}\le\ell\le\lambda_q^{-1}$. Fix a nonnegative smooth radial kernel $\psi$ of compact support in $\mathbb R^3$ with integral one. Write $\psi_\ell$ for the periodization of $x\mapsto\ell^{-3}\psi(x/\ell)$, and let $*$ denote convolution in space only. Set $v_\ell=v_q*\psi_\ell$ and let $A^\circ=A-\tfrac13\operatorname{tr}(A)I_3$ denote the trace-free part of a matrix, where $I_3$ is the identity. Define

$$
\mathring R_\ell=\mathring R_q*\psi_\ell+(v_q\otimes v_q)^\circ*\psi_\ell-(v_\ell\otimes v_\ell)^\circ.
$$

For every integer $N\ge0$ there is a constant $C$ depending only on $N,\alpha,M$ and the fixed kernel such that

$$
\|\mathring R_\ell\|_{N+\alpha}\le C\,\delta_{q+1}\ell^{-N+\alpha}.
$$

## Depends on

- [De Lellis–Székelyhidi Euler–Reynolds system and convex-integration subsolutions](de-lellis-szekelyhidi-reynolds-stress-subsolutions.md)
- [Mollification](../../../function-spaces/sobolev-spaces-and-variational-foundations/mollification.md)

## Proof depends on

None.

## Sources

- T. Buckmaster, C. De Lellis, L. Székelyhidi Jr., and V. Vicol, Onsager's conjecture for admissible weak solutions, Commun. Pure Appl. Math. 72(2) (2019), 229–274, doi:10.1002/cpa.21781; arXiv:1701.08678v1, §2.4, Eqs. (2.19), (2.21), and Proposition 2.2, Eq. (2.24).
