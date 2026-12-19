# Regular left endpoint traces of a Green row

**Lemma (Teschl, §9.3, (9.44)–(9.45), (9.52)–(9.54), (9.57), and the proof of Corollary 9.16).** Let $A$ be a self-adjoint realization on $(a,b)$ of the Sturm–Liouville expression $\tau v=r^{-1}(-(pv')'+qv)$, with leading coefficient $p$, potential coefficient $q$, weight $r$, and regular left endpoint $a$. Write $v^{[1]}=pv'$ for the quasi-derivative. For a real boundary angle $\alpha$, impose the left boundary condition $\cos\alpha\,f(a)-\sin\alpha\,f^{[1]}(a)=0$. Fix $z\in\rho(A)$, the resolvent set of $A$. Let $s_z=s(z,\cdot)$ and $c_z=c(z,\cdot)$ solve $\tau v=zv$ with initial data

$$
s_z(a)=\sin\alpha,\qquad s_z^{[1]}(a)=\cos\alpha,\qquad c_z(a)=\cos\alpha,\qquad c_z^{[1]}(a)=-\sin\alpha.
$$

Let $m_b(z)$ be the coefficient for which the normalized right Weyl solution $u=u_b(z)=c_z+m_b(z)s_z$ is square integrable near $b$ and satisfies the boundary condition of $A$ at $b$ if one is imposed. By regularity at $a$, $u$ belongs to $L^2((a,b),r(y)\,dy)$.

For $x,y\in(a,b)$, the kernel of $(A-z)^{-1}$ with respect to $r(y)\,dy$ is

$$
G(z,x,y)=\begin{cases}
s_z(x)u(y), & y\ge x,\\
u(x)s_z(y), & y\le x.
\end{cases}
$$

For each $x\in(a,b)$, put $G_x(y)=G(z,x,y)$, and for $y\ne x$ put $Q_x(y)=p(x)\partial_xG(z,x,y)$, using the continuous quasi-derivative representative on each side of $x=y$. The value on the diagonal does not affect the row as an $L^2$ element. Then, in $L^2((a,b),r(y)\,dy)$,

$$
G_x\longrightarrow \sin\alpha\,u,\qquad Q_x\longrightarrow \cos\alpha\,u\qquad(x\downarrow a).
$$

## Proof

By the Green kernel formula, taking the quasi-derivative in the first variable replaces only the factors that depend on $x$ on each branch. For the row $R_x=G_x$ take $(d,e)=(s_z,u)$; for $R_x=Q_x$ take $(d,e)=(s_z^{[1]},u^{[1]})$. The two branches give, for $y\ne x$ and hence almost everywhere in $y$,

$$
R_x-d(a)u=(d(x)-d(a))u+\mathbf{1}_{(a,x)}\bigl(e(x)s_z-d(x)u\bigr),
$$

where $\mathbf{1}_{(a,x)}$ is the indicator in the row variable $y$. Regularity at $a$ gives continuity of $d$ and $e$ up to $a$, so $d(x)\to d(a)$ and $e(x)\to e(a)$, and both stay bounded near $a$. Since $u$ is square integrable on the whole interval, the first term tends to zero in norm. Regularity also gives square integrability of $s_z$ and $u$ on a neighborhood of $a$, so the norms of their restrictions to $(a,x)$ tend to zero. Together with the bounded coefficients, this makes the second term tend to zero in norm. The initial data in the statement identify $d(a)$ as $\sin\alpha$ for $G_x$ and $\cos\alpha$ for $Q_x$.

## Depends on

- [Regular left basis and normalized right solution](regular-left-basis-and-normalized-right-solution.md)
- [The space $L^p$ of a measure](../../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=248), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, (9.44)–(9.45), p. 234; (9.52)–(9.54), p. 235; Lemma 9.15, (9.57), and the endpoint evaluation in the proof of Corollary 9.16, p. 236.
