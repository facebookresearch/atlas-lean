# SoS upper bounds for random order-d tensors

This page is about how well degree-$q$ sum-of-squares (SoS) certifies an upper bound on the maximum over the unit sphere of a random $\pm1$ tensor of order $d$, when the SoS degree $q$ can be larger than $d$. It asks how the certified bound compares with the true maximum as $q$ grows.

For an order-$d$ tensor $\mathcal{A}\in(\mathbb{R}^n)^{\otimes d}$ ($d\ge2$) write $\mathcal{A}(x)=\langle\mathcal{A},x^{\otimes d}\rangle=\sum_{i_1,\dots,i_d\in[n]}\mathcal{A}[i_1,\dots,i_d]\,x_{i_1}\cdots x_{i_d}$ and $\mathcal{A}_{\max}=\sup_{\|x\|_2=1}\mathcal{A}(x)$. A degree-$q$ pseudo-expectation ($q$ even) is a linear map $\tilde{\mathbb{E}}$ on real polynomials of degree at most $q$ in $x_1,\dots,x_n$ with $\tilde{\mathbb{E}}[1]=1$ and $\tilde{\mathbb{E}}[p^2]\ge0$ for every $p$ of degree at most $q/2$; it respects the constraint $\|x\|_2^q=1$ if $\tilde{\mathbb{E}}[p\cdot(\|x\|_2^q-1)]=0$ for every $p$ with $\deg(p\cdot(\|x\|_2^q-1))\le q$. For even $q\ge d$, the **degree-$q$ SoS relaxation** $\mathrm{SoS}_q(\mathcal{A}(x))$ is the maximum of $\tilde{\mathbb{E}}[\mathcal{A}(x)]$ over degree-$q$ pseudo-expectations respecting $\|x\|_2^q=1$; it satisfies $\mathcal{A}_{\max}\le\mathrm{SoS}_q(\mathcal{A}(x))$ and is computable by a semidefinite program of size $n^{O(q)}$.

Degree-$q$ SoS certifies an upper bound $B$ on $\mathcal{A}_{\max}$ when $\mathrm{SoS}_q(\mathcal{A}(x))\le B$, so no degree-$q$ pseudo-expectation respecting $\|x\|_2^q=1$ gives $\mathcal{A}(x)$ a value above $B$. A Rademacher entry takes the values $+1$ and $-1$ with probability $1/2$ each. $\tilde{O}(n)$ stands for $n\cdot(\log n)^{O(1)}$, with the implied constants allowed to depend on $d$. A probability $1-n^{-\Omega(1)}$ is at least $1-n^{-c}$ for a constant $c>0$.

**Theorem (SoS degree above tensor order).** Let $d\ge2$ and let $\mathcal{A}\in(\mathbb{R}^n)^{\otimes d}$ have independent Rademacher entries (the header of Theorem 1.2 in the source leaves $d\ge2$ implicit; the proof treats even $d\ge2$ in Theorem 4.4 and odd $d\ge3$ in Appendix A). For every even $q$ with $d\le q\le n$, with high probability degree-$q$ SoS certifies an upper bound $B$ on $\mathcal{A}_{\max}$ with

$$
\frac{B}{\mathcal{A}_{\max}}\le\left(\frac{\tilde{O}(n)}{q}\right)^{d/4-1/2}.
$$

For even $d$ this holds with $B=\mathrm{SoS}_q(\mathcal{A}(x))$ for the same even $q$ with $d\le q\le n$, with probability $1-n^{-\Omega(1)}$ (Theorems 4.4 and A.5 print $1-n^{\Omega(1)}$, an evident sign misprint for $1-n^{-\Omega(1)}$); for $d=3$ the bound reads $(\tilde{O}(n)/q)^{1/4}$.

## Expansion

The dual of the relaxation for a homogeneous polynomial $g$ of even degree $t$ is $\Lambda(g)=\inf\lambda_{\max}(M_g)$ over matrix representations $g(x)=(x^{\otimes t/2})^{\mathsf T}M_gx^{\otimes t/2}$, and pseudo-Cauchy-Schwarz gives $\mathcal{A}_{\max}\le\mathrm{SoS}_q(\mathcal{A}(x))\le\Lambda(\mathcal{A}(x)^{q/d})^{d/q}$ when $2d$ divides $q$. The upper bound picks a suitable matrix representation $M$ of $\mathcal{A}(x)^{q/d}$ built from the flattening $A[I,J]=\mathcal{A}[I\oplus J]$ and bounds $\|M\|_2\le\tilde{O}_d\big((n\log^5n/q^{1-2/d})^{q/4}\big)$ by the trace moment method; each such spectral bound is a degree-$q$ sum-of-squares proof that $\mathcal{A}(x)$ is at most $B$ on the sphere. For $d=3$ the proof uses the decomposition $\mathcal{A}(x)=\sum_\ell x_\ell(x^{\mathsf T}T_\ell x)$ (and the method generalizes to higher odd $d$). Raghavendra, Rao and Schramm obtained the analogous certificates for sparse random polynomials, which give the sub-exponential-time refutation of random CSPs that the [smoothed CSP refutation theorem](smoothed-csp-refutation.md) extends to worst-case scopes.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vijay Bhattiprolu, Venkatesan Guruswami, Euiwoong Lee, "Sum-of-Squares Certificates for Maxima of Random Tensors on the Sphere", *APPROX/RANDOM 2017* (RANDOM 2017, LIPIcs), 2017, arXiv:1605.00903v2, https://arxiv.org/abs/1605.00903 (Theorem 1.2; Theorem 4.4 for even $d$ and Theorem A.5 for $d=3$).
