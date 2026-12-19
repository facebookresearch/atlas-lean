# Polynomiality of the stable ELSV transform on the Lambert curve

**Theorem (Eynard–Mulase–Safnuk, §2, (2.14)).** Let $g\geq 0$ and $n\geq 1$ satisfy $2g-2+n>0$. For an ordered tuple $\mu=(\mu_1,\ldots,\mu_n)$ of positive integers, let $h_{g,\mu}$ be the connected simple Hurwitz number for the underlying unordered profile, weighted by inverse cover automorphism orders. Put $|\mu|=\sum_i\mu_i$, $r=2g-2+n+|\mu|$, and $a(\mu)=\prod_{k\geq 1}m_k(\mu)!$, where $m_k(\mu)$ counts the entries equal to $k$. Use the branch of $w=ze^{-z}$ with $z=0$ at $w=0$, and put $t=(1-z)^{-1}$. The series

$$\widehat H_{g,n}(t_1,\ldots,t_n)=\sum_{\mu_1,\ldots,\mu_n\geq 1}\frac{a(\mu)h_{g,\mu}}{r!}\prod_{i=1}^n w_i^{\mu_i},\qquad w_i=\left(1-\frac{1}{t_i}\right)e^{-(1-1/t_i)},$$

is a symmetric polynomial in the $t_i$. More precisely, put $\widehat\xi_0(t)=t-1$ and $\widehat\xi_{d+1}(t)=t^2(t-1)\,d\widehat\xi_d(t)/dt$ for $d\geq 0$. Then

$$\widehat H_{g,n}(t_1,\ldots,t_n)=\sum_{\substack{d_1,\ldots,d_n\geq 0\\ \sum_i d_i\leq 3g-3+n}}\left(\int_{\overline{\mathcal M}_{g,n}}\Lambda_g^\vee(1)\prod_{i=1}^n\psi_i^{d_i}\right)\prod_{i=1}^n\widehat\xi_{d_i}(t_i).$$

Here $\overline{\mathcal M}_{g,n}$ is the moduli stack of stable $n$-pointed genus-$g$ curves, $\psi_i$ is the cotangent-line class at mark $i$, and $\Lambda_g^\vee(1)=\sum_{j=0}^g(-1)^j\lambda_j$, with $\lambda_j$ the $j$-th Chern class of the Hodge bundle and $\lambda_0=1$.

**Proof.** Expand the ELSV denominator in powers of the cotangent-line classes. The sum over the ordered profile then factors, for each tuple of exponents, into one-variable series $\sum_{k\geq 1}k^{k+d}w^k/k!$. By (2.6) and (2.10)–(2.12), these start at $t-1$ for $d=0$, and applying $w\,d/dw=t^2(t-1)\,d/dt$ advances the exponent $d$ by one. This gives the polynomial formula. Differentiating once in each variable gives the Hurwitz differential of Definition 4.2. It can have poles only at $t_i=\infty$, or equivalently $z_i=1$, because each differentiated factor is a polynomial times $dt_i$.

## Depends on

- [Simple and double Hurwitz numbers](simple-and-double-hurwitz-numbers.md)
- [The Ekedahl–Lando–Shapiro–Vainshtein (ELSV) formula](elsv-formula-and-its-proof/elsv-formula-for-simple-hurwitz-numbers.md)

## Sources

- B. Eynard, M. Mulase, and B. Safnuk, *The Laplace transform of the cut-and-join equation and the Bouchard–Mariño conjecture on Hurwitz numbers*, Publ. Res. Inst. Math. Sci. 47 (2011), pp. 629–670, §2, (2.3)–(2.14), and §4, (4.7) and Definition 4.2, [arXiv:0907.5224v3](https://arxiv.org/pdf/0907.5224).
