# Integral bound for a Merkl cutoff logarithm

**Lemma (Bruin, Appendix, proof of Theorem 3.1.2).** Let $X$ be a compact connected Riemann surface of positive genus with Arakelov form $\mu$. Take an atlas of charts $(U_j,z_j)$ onto the open unit disk, with $\mu=iF_j\,dz_j\wedge d\overline{z_j}$ and $0\le F_j\le c_1$ for a constant $c_1>0$. Fix $1/2<r_1<r_2<r_4<1$ and write $U_j^{r_1}=\{x\in U_j:|z_j(x)|<r_1\}$. Assume these smaller disks cover $X$, and let $\{\varphi^j\}$ be a continuous partition of unity subordinate to them.

Let $\chi^{(k)}$ be a smooth radial cutoff in chart $k$, with values in $[0,1]$, equal to $1$ for $|z_k|\le r_2$ and to $0$ for $|z_k|\ge r_4$. For $b\in U_k^{r_1}$, set $l_b^{(k)}(x)=\frac{\chi^{(k)}(x)}{2\pi}\log|z_k(x)-z_k(b)|$ for $x\in U_k\setminus\{b\}$ and set it to zero for $x\notin U_k$. Then for every chart index $k$ and every $x\in X$,

$$\left|\int_{U_k^{r_1}\setminus\{x\}}\varphi^k(b)\,l_b^{(k)}(x)\,\mu(b)\right|\le\frac{c_1}{2}.$$

## Depends on

- [Arakelov $(1,1)$-form and Arakelov–Green function](arakelov-green-function.md)

## Sources

- P. Bruin, *Appendix: Merkl's method of bounding Green functions*, in A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, proof of Theorem 3.1.2, p. 137, estimate for the individual partition-of-unity integral.
