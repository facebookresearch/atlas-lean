# Necessary unit-cell mass bounds for a line potential

Let $H_0=-d^2/dx^2$ on $L^2(\mathbb R)$ with domain $H^2(\mathbb R)$ and form domain $H^1(\mathbb R)$. Let $q$ be a real measurable potential and $I_j=[j,j+1]$ for $j\in\mathbb Z$.

- If multiplication by $q$ is relatively operator bounded with respect to $H_0$, then $q\in L^2_{\mathrm{loc}}(\mathbb R)$ and $\sup_j\int_{I_j}|q|^2<\infty$.
- If the multiplication form $v_q[u]=\int_{\mathbb R}q|u|^2$ is relatively form bounded with respect to $H_0$, then $q\in L^1_{\mathrm{loc}}(\mathbb R)$ and $\sup_j\int_{I_j}|q|<\infty$.

In the second assertion the potential form has its usual domain $\{u\in L^2:\int |q|\,|u|^2<\infty\}$. Relative form boundedness includes containment of $H^1$ in this domain; a conditionally convergent signed integral is not meant.

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md): in one dimension the operator acts by $-u^{\prime\prime}$. Relative operator boundedness means its domain is contained in $D(M_q)$ and $\|qu\|_2\le a\|u^{\prime\prime}\|_2+b\|u\|_2$ there for some $a,b\ge0$.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): in the form case $|q|^{1/2}u$ must be square integrable on the entire form domain and $|v_q[u]|\le a\|u^\prime\|_2^2+b\|u\|_2^2$ there. Local integrability is with respect to Lebesgue measure.

## Proof depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): choose a real smooth cutoff $\eta$ equal to one on $[0,1]$ and supported in $(-1,2)$; write $\eta_j(x)=\eta(x-j)$. In the operator case $\int_{I_j}|q|^2\le\|q\eta_j\|_2^2\le(a\|\eta^{\prime\prime}\|_2+b\|\eta\|_2)^2$ since translations preserve the derivative norms. In the form case, testing domain inclusion with each $\eta_j$ first shows $m_j=\int_{I_j}|q|<\infty$. In either case every compact interval meets only finitely many cells, giving the stated local integrability.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): if the finite $m_j$ were unbounded, select $j_k$ pairwise at least four apart with $m_{j_k}\ge4^k$ for $k\ge1$. Each choice discards only finitely many indices. Put $u=\sum_{k\ge1}2^{-k}\eta_{j_k}$. The supports are disjoint and locally finite; the squared norms of $u$ and of its derivative are bounded by $(\|\eta\|_2^2+\|\eta^\prime\|_2^2)\sum_k4^{-k}$, so $u\in H^1$. But its squared modulus is $4^{-k}$ on $I_{j_k}$. Integrating the increasing sums of these nonnegative cell contributions yields $\int |q|\,|u|^2\ge\sum_k4^{-k}m_{j_k}=\infty$. This contradicts form-domain inclusion without discarding cancellations in a signed inequality.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=267), AMS Graduate Studies in Mathematics 157 (2014), §9.7. Necessity of the two local-integrability and uniform unit-cell bounds is posed as an exercise in Problem 9.17, printed p. 255. See (9.117)–(9.121), printed p. 250, for the free operator, form and cell conditions, and §6.5, printed pp. 174–175, for relative form boundedness.
