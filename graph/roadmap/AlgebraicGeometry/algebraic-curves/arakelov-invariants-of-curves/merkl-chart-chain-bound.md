# Merkl's chart-chain bound for the two-point potential

**Lemma (Bruin, Appendix, Lemma A.5).** Let $X$ be a compact connected Riemann surface of positive genus with Arakelov form $\mu$. For $a,b\in X$, let $g_{a,b}$ be the real two-point potential, smooth on $X\setminus\{a,b\}$ and normalized by $d{*}d\,g_{a,b}=\delta_a-\delta_b$ in distributions and $\int_X g_{a,b}\,\mu=0$. Here $*$ is the Hodge star on one-forms and $\delta_p$ is the Dirac mass at $p$.

Take $n\ge1$ charts $(U_j,z_j)$, $1\le j\le n$, onto the open unit disk. Fix $1/2<r_1<r_2<r_4<1$ such that the disks $U_j^{r_1}=\{x\in U_j:|z_j(x)|<r_1\}$ cover $X$. Assume all transition derivatives are bounded in absolute value by $M\ge1$ on the overlaps. Choose a smooth function $\widetilde\chi:[0,\infty)\to[0,1]$ equal to $1$ on $[0,r_2]$ and to $0$ on $[r_4,\infty)$. Let $\chi^{(j)}=\widetilde\chi(|z_j|)$ on $U_j$ and zero off $U_j$. For $p\in U_j^{r_1}$, set $l_p^{(j)}(x)=\frac{\chi^{(j)}(x)}{2\pi}\log|z_j(x)-z_j(p)|$ on $U_j\setminus\{p\}$ and set it to zero off $U_j$.

Assume $c_4>0$ is such that for every $1\le j\le n$ and all $a,b\in U_j^{r_1}$ one has $|g_{a,b}(x)-l_a^{(j)}(x)+l_b^{(j)}(x)|<c_4$ for every $x\in X\setminus\{a,b\}$. Then for any $1\le j,k\le n$ and $a\in U_j^{r_1}$, $b\in U_k^{r_1}$, not necessarily in the same chart, one has

$$\sup_{x\in X\setminus\{a,b\}}\bigl|g_{a,b}(x)-l_a^{(j)}(x)+l_b^{(k)}(x)\bigr|\le c_5,\qquad c_5=n c_4+\frac{n-1}{2\pi}\log\!\left(M\frac{r_4+r_1}{r_2-r_1}\right).$$

## Depends on

- [Arakelov $(1,1)$-form and Arakelov–Green function](arakelov-green-function.md)

## Proof depends on

- [Merkl's comparison of cutoff logarithms on overlaps](merkl-cutoff-logarithms-on-overlaps.md)

## Sources

- P. Bruin, *Appendix: Merkl's method of bounding Green functions*, in A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, p. 127 for the two-point normalization and Lemma A.5, pp. 135–136, for the chart-chain estimate.
