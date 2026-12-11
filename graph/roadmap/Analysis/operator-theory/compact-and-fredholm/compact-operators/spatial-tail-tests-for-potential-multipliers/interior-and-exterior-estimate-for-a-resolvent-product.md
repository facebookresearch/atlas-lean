# Interior and exterior estimate for a resolvent product

Let $H_0=-\Delta$ on $D(H_0)=H^2(\mathbb R^n)\subset L^2(\mathbb R^n)$, and set $R_0(z)=(H_0-zI)^{-1}$ for $z\in\rho(H_0)$. Let $V$ denote multiplication by a measurable function on its maximal $L^2$ domain. Assume $D(H_0)\subset D(V)$ and for every $a>0$ there is $b_a\ge0$ such that $\|Vu\|_2\le a\|H_0u\|_2+b_a\|u\|_2$ for $u\in D(H_0)$. For $R>0$ take $\phi\in C_c^\infty(\mathbb R^n)$ with $0\le\phi\le1$ and $\phi=1$ on $|x|\le R$. For every $v\in L^2$ and each pair $a,b_a$ from that bound,

$$\|VR_0(z)v\|_2\le \|(1-\phi)VR_0(z)\|\,\|v\|_2+a\|H_0\phi R_0(z)v\|_2+b_a\|\phi R_0(z)v\|_2.$$

Here $\phi$ acts by multiplication, preserves $D(H_0)$, and $H_0\phi R_0(z)$ is bounded on $L^2$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Almost everywhere bound for a multiplication operator](../../../integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-apply-le-of-ae-bound.md): multiplication by a smooth cutoff or its complement is bounded by the essential supremum.
- [Closedness of a partial linear map](../../../spectral-theory/partial-hilbert-operators/closed-partial-linear-map.md): the free operator is closed and $\phi R_0(z)$ is bounded with range in its domain; use the closed graph theorem on the composite.

## Expansion

Attach preservation of the free $H^2$ domain by a smooth compact cutoff and the closed-graph boundedness argument for $H_0\phi R_0(z)$ in the proof of Lemma 11.5, p. 281 (Theorem 2.9, p. 75).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=293), 2nd ed., AMS Graduate Studies in Mathematics 157, §11.2, proof of Lemma 11.5, cutoff, displayed estimate and boundedness argument, pp. 280–281; relative bound (6.1), p. 157, and free domain (7.31), p. 198.
