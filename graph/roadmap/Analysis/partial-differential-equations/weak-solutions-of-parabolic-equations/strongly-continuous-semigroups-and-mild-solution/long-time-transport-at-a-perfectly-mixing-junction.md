# Long-time transport at a perfectly mixing junction

Consider finitely many directed intervals $0<x<L_j$ of positive lengths, with unit-speed transport $\partial_t u_j+\partial_xu_j=0$. Each interval returns to the same junction. At every time the value sent into **each** interval is the same weighted average of the values arriving there:

$$u_j(t,0)=g(t)=\sum_i p_i u_i(t,L_i),\qquad p_i>0,\qquad\sum_i p_i=1.$$

On the space $H=\bigoplus_j L^2(0,L_j;\mathbb C)$ use $\|f\|_H^2=\sum_j p_j\int_0^{L_j}|f_j|^2$. The characteristic evolution $S(t)$ is a strongly continuous contraction semigroup. Write $o_j(t)$ for the outgoing time trace on interval $j$, and let $P_0 f$ be the constant state of value $\sum_jp_j\int f_j/(\sum_jp_j L_j)$. The weighted integral is conserved and

$$\|f\|_H^2-\|S(t)f\|_H^2=\int_0^t\sum_j p_j|o_j(s)-g(s)|^2\,ds.$$

If some ratio $L_i/L_j$ is irrational, then $S(t)f\to P_0f$ in $H$ for **every** $f$. Nevertheless $\|S(t)-P_0\|_{H\to H}=1$ at every finite $t\ge0$.

If instead all ratios are rational, take $h>0$ such that $L_j=n_jh$ with positive integers $n_j$ of greatest common divisor one. For $0<y<h$ set

$$a_f(y)=\frac{\sum_jp_j\sum_{k=0}^{n_j-1} f_j(kh+y)}{\sum_jp_j n_j},$$

and extend $a_f$ periodically with period $h$. Let $P_h f$ put this profile on every interval. It is an orthogonal projection. The solution approaches the translating state $a_f(x-t)$ on all intervals, not in general the constant mean. More precisely let $m=\max_j n_j$ and

$$q(z)=z^m-\sum_j p_j z^{m-n_j}.$$

If $m>1$, put $r=\max\{|z|:q(z)=0,\ z\ne1\}$. Then $0<r<1$ and for each $r<\rho<1$ there is $C_\rho<\infty$, depending only on the weights, the integers $n_j$ and $\rho$, such that

$$\|S(t)(I-P_h)\|\le C_\rho\rho^{\lfloor t/h\rfloor},\qquad \lim_{t\to\infty}\|S(t)(I-P_h)\|^{1/t}=r^{1/h}.$$

Thus tracking cannot be exact in finite time for all inputs when $m>1$. For $m=1$ all lengths equal $h$ and tracking is exact after one traversal, including the single-loop case in which it is already exact at time zero.

## Depends on

- [Strongly continuous semigroups of operators](../../../operator-theory/bounded-operators/chaotic-semigroups-and-operators/is-czero-semigroup.md): continuity here is of each orbit in the weighted $L^2$ norm. Endpoint outputs for arbitrary $L^2$ data are time traces obtained from characteristics; they are not pointwise evaluation of an arbitrary $L^2$ representative.

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Integral identities for a strongly continuous semigroup and its generator](../../../operator-theory/integral-identities-for-semigroup-generators.md)
- [Jordan normal form](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=51), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.2.1, Example 2.2.1, printed p. 41, for translation along constant-speed characteristics. The main result is derived here.
