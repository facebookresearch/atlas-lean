# Two independent real-energy solutions cannot both be square integrable at a limit-point endpoint

**Lemma (Teschl, §9.2, Theorem 9.9).** On an open interval $(a,b)\subseteq\mathbb R$, let $\tau f=r^{-1}(-(pf')'+qf)$, where $p^{-1}$ and $r$ are positive almost everywhere and $p^{-1},q,r$ are locally integrable with $q$ real. Assume that $b$ is limit point, meaning that

$$\lim_{x\to b^-}\bigl(f(x)(pg')(x)-(pf')(x)g(x)\bigr)=0$$

for every pair $f,g$ in the maximal domain. This domain consists of functions $f$ with $f$ and $\tau f$ in $L^2((a,b),r\,dt)$ and with $f$ and $pf'$ locally absolutely continuous on $(a,b)$.

Fix $\lambda\in\mathbb R$ and let $s,c$ be linearly independent solutions of $(\tau-\lambda)u=0$, where a solution has $u$ and $pu'$ locally absolutely continuous on $(a,b)$. For every $d\in(a,b)$, at least one of the integrals

$$\int_d^b |s(t)|^2r(t)\,dt,\qquad \int_d^b |c(t)|^2r(t)\,dt$$

is infinite. Indeed, if both were finite, every solution at $\lambda$ would be square integrable near $b$ because $s,c$ span the solution space. The Weyl alternative would then make $b$ limit circle.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.1, (9.1)–(9.5), pp. 217–218, and §9.2, limit-point definition, p. 223, and Theorem 9.9, pp. 227–228.
