# Necessary unit-cell mass bounds for a line potential

Let $H_0=-d^2/dx^2$ on $L^2(\mathbb R)$ with domain $H^2(\mathbb R)$ and form domain $H^1(\mathbb R)$. Let $q$ be a real measurable potential and $I_j=[j,j+1]$ for $j\in\mathbb Z$.

- If multiplication by $q$ is relatively operator bounded with respect to $H_0$, then $q\in L^2_{\mathrm{loc}}(\mathbb R)$ and $\sup_j\int_{I_j}|q|^2<\infty$.
- If the multiplication form $v_q[u]=\int_{\mathbb R}q|u|^2$ is relatively form bounded with respect to $H_0$, then $q\in L^1_{\mathrm{loc}}(\mathbb R)$ and $\sup_j\int_{I_j}|q|<\infty$.

In the second assertion the potential form has its usual domain $\{u\in L^2:\int |q|\,|u|^2<\infty\}$. Relative form boundedness includes containment of $H^1$ in this domain; a conditionally convergent signed integral is not meant.

## Depends on

- [Fourier realization of the negative Laplacian](fourier-realization-of-the-negative-laplacian.md): in one dimension the operator acts by $-u^{\prime\prime}$. Relative operator boundedness means its domain is contained in $D(M_q)$ and $\|qu\|_2\le a\|u^{\prime\prime}\|_2+b\|u\|_2$ there for some $a,b\ge0$.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^k(\mathbb R)=W^{k,2}(\mathbb R)$. The operator domain is $H^2(\mathbb R)$, and the form of $H_0$ is $\|u^\prime\|_2^2$ on the form domain $H^1(\mathbb R)$.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): in the form case $|q|^{1/2}u$ must be square integrable on the entire form domain and $|v_q[u]|\le a\|u^\prime\|_2^2+b\|u\|_2^2$ there. Local integrability is with respect to Lebesgue measure.

## Proof depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)

## Expansion

A good expansion links:

- relative operator boundedness of an operator with respect to a self-adjoint operator (a definition page);
- relative form boundedness of a form with respect to the form of a self-adjoint operator, and the domain of a multiplication form (a definition page; Teschl, §6.5, printed pp. 174–175);
- local $p$-integrability $L^p_{\mathrm{loc}}(\mathbb R)$ (a definition page);
- a smooth real cutoff on $\mathbb R$ with values in $[0,1]$, equal to one on $[0,1]$ and vanishing outside $[-1,2]$;
- smooth compactly supported functions lie in $H^2(\mathbb R)$, with weak derivatives equal to the classical ones;
- an $L^2$-convergent sequence has a subsequence converging almost everywhere.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=267), AMS Graduate Studies in Mathematics 157 (2014), §9.7: (9.117)–(9.121), printed p. 250, for the free operator, its form and the unit-cell quantities; §6.5, printed pp. 174–175, for relative form boundedness and the domain of a multiplication form. The main result is derived here.
