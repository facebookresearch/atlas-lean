# Merkl's bound for the Arakelov–Green function

This node is still to be broken down. Let $X$ be a compact connected Riemann surface of positive
genus, with [Arakelov $(1,1)$-form](arakelov-green-function.md) $\mu$ and Arakelov–Green function
$\mathrm{gr}_X$. A **Merkl atlas** for $X$ is a quadruple $(\{(U_j, z_j)\}_{j=1}^n, r_1, M, c_1)$,
where $\{(U_j, z_j)\}_{j=1}^n$ is a finite atlas for $X$ and $\frac12 < r_1 < 1$, $M \ge 1$ and
$c_1 > 0$ are real numbers, such that:

1. each $z_j U_j$ is the open unit disc;
2. the open sets $U_j^{r_1} := \{x \in U_j : \lvert z_j(x) \rvert < r_1\}$, $1 \le j \le n$,
   cover $X$;
3. for all $1 \le j, j' \le n$, the function $\lvert dz_j / dz_{j'} \rvert$ on $U_j \cap U_{j'}$
   is bounded above by $M$;
4. for $1 \le j \le n$, writing $\mu = i F_j \, dz_j \wedge d\overline{z_j}$ on $U_j$, one has
   $0 \le F_j(x) \le c_1$ for all $x \in U_j$.

**Theorem (Merkl).** Let $(\{(U_j, z_j)\}_{j=1}^n, r_1, M, c_1)$ be a Merkl atlas for $X$. Then

$$\sup_{(X \times X) \setminus \Delta} \mathrm{gr}_X \le \frac{330 \, n}{(1 - r_1)^{3/2}} \log
\frac{1}{1 - r_1} + 13.2 \, n c_1 + (n - 1) \log M.$$

Furthermore, for every index $j$ and all $x \ne y$ in $U_j^{r_1}$,

$$\bigl\lvert \mathrm{gr}_X(x, y) - \log \lvert z_j(x) - z_j(y) \rvert \bigr\rvert \le \frac{330 \,
n}{(1 - r_1)^{3/2}} \log \frac{1}{1 - r_1} + 13.2 \, n c_1 + (n - 1) \log M.$$

Merkl proved the bound without explicit constants and without the dependence on $r_1$; the
explicit form is Bruin's.

## Depends on

- [Arakelov $(1,1)$-form and Arakelov–Green function](arakelov-green-function.md)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

- Define, for $a,b\in X$, $g_{a,b}$ as the smooth function on $X\setminus\{a,b\}$ with $d{*}d\,g_{a,b}=\delta_a-\delta_b$ and $\int g_{a,b}\,\mu=0$, and $g_{a,\mu}(x)=\int_{b\in X\setminus\{x\}}g_{a,b}(x)\,\mu(b)$ (Bruin, 2014, Appendix, p. 127).
- Define, for a chart $(U,z)$ of the atlas and real numbers $r_2,r_4$ with $r_1<r_2<r_4<1$ and $r_1\le r_4^2$: $U^r=\{x\in U:|z(x)|<r\}$ for $0<r<1$; a smooth function $\tilde\chi\colon\mathbb R_{\ge0}\to[0,1]$ with $\tilde\chi(r)=1$ for $r\le r_2$ and $\tilde\chi(r)=0$ for $r\ge r_4$; the smooth function $\chi$ on $X$ equal to $\tilde\chi(|z|)$ on $U$ and to $0$ off $U$, and $\chi^c=1-\chi$; for $a,b\in U^{r_1}$, $f_{a,b}=\frac1{2\pi}\log\Bigl|\frac{(z-z(a))(\overline{z(a)}z-r_4^2)}{(z-z(b))(\overline{z(b)}z-r_4^2)}\Bigr|$ on $U\setminus\{a,b\}$, with $\chi^cf_{a,b}$ extended by $0$ at $a$ and $b$; and, for square-integrable real $1$-forms on $A=U^{r_4}\setminus\overline{U^{r_2}}$, $\langle\alpha,\beta\rangle_A=\int_A\alpha\wedge{*}\beta$ and $\lVert\alpha\rVert_A^2=\langle\alpha,\alpha\rangle_A$ (Bruin, 2014, Appendix, pp. 127–128, which fixes only $r_1<r_2<r_4<1$; the condition $r_1\le r_4^2$ is added here, as recorded in the pull request).
- Prove that $d{*}d\,g_{a,\mu}=\delta_a-\mu$ and $\int g_{a,\mu}\,\mu=0$ (stated without proof in Bruin, 2014, Appendix, p. 127).
- Prove that $2\pi g_{a,\mu}(b)=\mathrm{gr}_\mu(a,b)$ (Bruin, 2014, Appendix, p. 127).
- Prove that for every real harmonic function $g$ on the annulus $A=U^{r_4}\setminus\overline{U^{r_2}}$ of a chart with $\lVert dg\rVert_A$ finite, $\max_{|z|=r_3}g-\min_{|z|=r_3}g\le\frac{2\sqrt\pi}{r_4-r_2}\lVert dg\rVert_A$, where $r_3=(r_2+r_4)/2$ (Bruin, 2014, Appendix, Lemma A.1 and its proof, pp. 128–129).
- Prove that for $a,b\in U^{r_1}$ there is a smooth function $\tilde g_{a,b}$ on $X$, unique up to an additive constant, with $d{*}d\,\tilde g_{a,b}=d{*}d(\chi^c f_{a,b})$ on $U$ and $0$ off $U$, and $\lVert d\tilde g_{a,b}\rVert_A\le\lVert d(\chi^c f_{a,b})\rVert_A$ (Bruin, 2014, Appendix, Lemma A.2 and its proof, pp. 129–130).
- Prove that $\max_X\tilde g_{a,b}-\min_X\tilde g_{a,b}\le c_3(r_1,r_2,r_4,\lambda)$, with $\lambda=\max_{r_2\le r\le r_4}|\tilde\chi'(r)|$ and $c_3(r_1,r_2,r_4,\lambda)=4\sqrt{\frac{r_4+r_2}{r_4-r_2}}\Bigl(\frac\lambda2\log\frac{(r_1+r_4)^2}{(r_2-r_1)(r_4-r_1)}+\frac1{r_2-r_1}+\frac{r_1}{r_4(r_4-r_1)}\Bigr)+\frac2\pi\log\frac{(r_1+r_4)^2}{(r_2-r_1)(r_4-r_1)}$ (Bruin, 2014, Appendix, Lemma A.3 and its proof, pp. 130–132).
- Prove that for $a,b\in U^{r_1}$, $\max_X|g_{a,b}-l_a+l_b|<c_4$, where $l_a=(\chi/2\pi)\log|z-z(a)|$ on $U$ and $0$ off $U$, and $c_4=c_3(r_1,r_2,r_4,\lambda)+\frac1{2\pi}\log\frac{r_4+r_1}{r_4-r_1}+\bigl(\frac83\log2-\frac14\bigr)\frac{c_1}{r_4^2}$ (stated without proof in Bruin, 2014, Appendix, Lemma A.4, pp. 133–134).
- Prove that for $a,b\in X$ and indices $j,k$ with $a\in U_j^{r_1}$ and $b\in U_k^{r_1}$, $\sup_X\bigl|g_{a,b}-l^{(j)}_a+l^{(k)}_b\bigr|\le c_5$, where $c_5=n\,c_4+\frac{n-1}{2\pi}\log\bigl(M\frac{r_4+r_1}{r_2-r_1}\bigr)$ (Bruin, 2014, Appendix, Lemma A.5 and its proof, pp. 135–136).
- Prove that for a continuous partition of unity $\{\varphi^k\}$ subordinate to $\{U_k^{r_1}\}$, every index $k$ and all $x\in X$, $\bigl|\int_{b\in U_k^{r_1}}\varphi^k(b)\,l_b^{(k)}(x)\,\mu(b)\bigr|\le c_1/2$ (stated without proof in Bruin, 2014, Appendix, proof of Theorem 3.1.2, p. 137).
- Prove that for $a\in U_j^{r_1}$, $\sup_X\bigl|g_{a,\mu}-l_a^{(j)}\bigr|\le c_5+nc_1/2$ (Bruin, 2014, Appendix, proof of Theorem 3.1.2, pp. 136–137).
- Prove that for $a\in U_j^{r_1}$, $\sup_X g_{a,\mu}\le\sup_X\bigl(g_{a,\mu}-l_a^{(j)}\bigr)+\log(r_4+r_1)/(2\pi)$ (Bruin, 2014, Appendix, proof of Theorem 3.1.2, p. 137).
- Prove that in the limit $r_4\to1$, $\lambda\to1/(1-r_2)$, with $r_2=0.39+0.61r_1$ and $0.54\le r_1<1$, $c_5\le\frac{52.4\,n}{(1-r_1)^{3/2}}\log\frac1{1-r_1}+1.60\,n\,c_1+\frac{n-1}{2\pi}\log M$ (stated without proof in Bruin, 2014, Appendix, proof of Theorem 3.1.2, p. 137).

A good expansion follows Bruin's appendix: the functions $g_{a,b}$ and $g_{a,\mu}$ with
$2\pi g_{a,\mu}(b) = \mathrm{gr}_\mu(a, b)$ (p. 127); Lemma A.1, on real harmonic functions on the
annulus $U^{r_4} \setminus U^{r_2}$ of a chart (p. 128); the smooth functions $\tilde g_{a,b}$ of Lemma A.2
(p. 129); the bounds
of Lemmas A.3, A.4 and A.5 (pp. 130, 133 and 135); and the assembly with a partition of unity
subordinate to the cover $\{U_j^{r_1}\}$ and the choice $r_2 = 0.39 + 0.61 r_1$ (pp. 136–137).

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, Definition 3.1.1 and Theorem 3.1.2, pp. 104–105.
- P. Bruin, *Appendix: Merkl's method of bounding Green functions*, in A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, pp. 126–137, <https://doi.org/10.2140/ant.2014.8.89>, proof of Theorem 3.1.2, pp. 126–137.
- F. Merkl, *An upper bound for Green functions on Riemann surfaces*, in *Computational aspects of
  modular forms and Galois representations*, Ann. of Math. Stud. 176, Princeton Univ. Press, 2011,
  203–215, Theorem 10.1, as cited by Javanpeykar, p. 104 (not read here).
