# Weighted variation of parameters for a change of spectral parameter

**Lemma (Teschl, §9.1, Lemma 9.2, applied in the proof of Theorem 9.9).** On an interval $(a,b)$, let $\tau f=r^{-1}(-(pf')'+qf)$, with $p^{-1},q,r$ locally integrable, $p^{-1}$ and $r$ positive almost everywhere, and $q$ real. Solutions are understood to have $u$ and $pu'$ locally absolutely continuous. Let $z_0,z\in\mathbb C$, and let $u_1,u_2$ solve $(\tau-z_0)u_j=0$ for $j=1,2$, normalized by the modified Wronskian $u_1(pu_2')-(pu_1')u_2=1$. Fix $d\in(a,b)$. For every solution $u$ of $(\tau-z)u=0$, there are constants $A,B\in\mathbb C$ such that for $d<x<b$,

$$u(x)=A u_1(x)+B u_2(x)+(z-z_0)\int_d^x\bigl(u_1(x)u_2(t)-u_2(x)u_1(t)\bigr)u(t)r(t)\,dt.$$

This is the variation-of-parameters formula (9.10) with forcing term $(z-z_0)u$ at the parameter $z_0$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, (9.1) and (9.5), pp. 217–218, and Lemma 9.2, (9.10), pp. 219–220; §9.2, proof of Theorem 9.9, p. 227.
