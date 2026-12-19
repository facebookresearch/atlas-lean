# Merkl's bound for the averaged Green potential

**Lemma (Bruin, Appendix, proof of Theorem 3.1.2).** Let $X$ be a compact connected Riemann surface of positive genus with Arakelov probability form $\mu$. Take $n\ge1$ charts $(U_k,z_k)$, $1\le k\le n$, onto the open unit disk, with transition derivatives bounded in absolute value by $M\ge1$ on all overlaps. Assume $\mu=iF_k\,dz_k\wedge d\overline{z_k}$ on $U_k$ and $0\le F_k\le c_1$ for a constant $c_1>0$. Fix $1/2<r_1<r_2<r_4<1$ such that the disks $U_k^{r_1}=\{x\in U_k:|z_k(x)|<r_1\}$ cover $X$.

Choose a smooth function $\widetilde\chi:[0,\infty)\to[0,1]$ equal to $1$ on $[0,r_2]$ and to $0$ on $[r_4,\infty)$. Let $\chi^{(k)}=\widetilde\chi(|z_k|)$ on $U_k$ and zero off $U_k$. For $p\in U_k^{r_1}$, set $l_p^{(k)}(x)=\frac{\chi^{(k)}(x)}{2\pi}\log|z_k(x)-z_k(p)|$ on $U_k\setminus\{p\}$ and set it to zero off $U_k$.

For $a,b\in X$, let $g_{a,b}$ be the real two-point potential, smooth on $X\setminus\{a,b\}$, with $d{*}d\,g_{a,b}=\delta_a-\delta_b$ in distributions and $\int_X g_{a,b}\,\mu=0$, where $*$ is the Hodge star on one-forms and $\delta_p$ is the Dirac mass at $p$. Assume $c_4>0$ is such that for every $1\le k\le n$ and all $a,b\in U_k^{r_1}$, the remainder $|g_{a,b}(x)-l_a^{(k)}(x)+l_b^{(k)}(x)|$ is less than $c_4$ for every $x\in X\setminus\{a,b\}$. Set

$$c_5=n c_4+\frac{n-1}{2\pi}\log\!\left(M\frac{r_4+r_1}{r_2-r_1}\right).$$

For $a\in X$ and $x\in X\setminus\{a\}$ define

$$g_{a,\mu}(x)=\int_{X\setminus\{x\}}g_{a,b}(x)\,\mu(b).$$

For every $1\le j\le n$ with $a\in U_j^{r_1}$,

$$\sup_{x\in X\setminus\{a\}}\bigl|g_{a,\mu}(x)-l_a^{(j)}(x)\bigr|\le c_5+\frac{n c_1}{2}.$$

With a continuous partition of unity subordinate to the smaller disks $U_k^{r_1}$, insert and subtract $l_b^{(k)}$ in the $k$th integral. The chart-chain bound controls each two-point remainder by $c_5$, and the weights sum to one, so the remainders contribute at most $c_5$ in total. Each of the $n$ cutoff-logarithm integrals contributes at most $c_1/2$ in absolute value.

## Depends on

- [Arakelov $(1,1)$-form and Arakelov–Green function](arakelov-green-function.md)

## Proof depends on

- [Merkl's chart-chain bound for the two-point potential](merkl-chart-chain-bound.md)
- [Integral bound for a Merkl cutoff logarithm](merkl-cutoff-logarithm-integral-bound.md)

## Sources

- P. Bruin, *Appendix: Merkl's method of bounding Green functions*, in A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, p. 127 for the potential normalizations, Lemma A.5, pp. 135–136, for $c_5$, and proof of Theorem 3.1.2, pp. 136–137, for the partition-of-unity decomposition and averaged-potential estimate.
