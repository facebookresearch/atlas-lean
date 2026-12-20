# Merkl's comparison of cutoff logarithms on overlaps

**Lemma (Bruin, Appendix, equation (4)).** Let $X$ be a compact connected Riemann surface of positive genus. Let $(U_j,z_j)$ and $(U_k,z_k)$ be charts onto the open unit disk, with both transition derivatives bounded in absolute value by $M\ge 1$ on the overlap. Fix $1/2<r_1<r_2<r_4<1$ and a smooth function $\widetilde\chi:[0,\infty)\to[0,1]$ equal to $1$ on $[0,r_2]$ and to $0$ on $[r_4,\infty)$. For $\nu\in\{j,k\}$, set $U_\nu^r=\{x\in U_\nu:|z_\nu(x)|<r\}$ and let $\chi^{(\nu)}=\widetilde\chi(|z_\nu|)$ on $U_\nu$, extended by zero elsewhere.

For $a\in U_j^{r_1}\cap U_k^{r_1}$, define $l_a^{(\nu)}(x)=\frac{\chi^{(\nu)}(x)}{2\pi}\log|z_\nu(x)-z_\nu(a)|$ on $U_\nu\setminus\{a\}$ and set it to zero off $U_\nu$. Then

$$\sup_{x\in X\setminus\{a\}}\bigl|l_a^{(k)}(x)-l_a^{(j)}(x)\bigr|\le\frac{1}{2\pi}\log\!\left(M\frac{r_4+r_1}{r_2-r_1}\right).$$

## Sources

- P. Bruin, *Appendix: Merkl's method of bounding Green functions*, in A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, equation (4) and its proof within Lemma A.5, pp. 135–136.
