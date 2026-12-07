# Tight SoS bounds for random order-q tensors

This page is about the degree-$q$ sum-of-squares (SoS) relaxation of the maximum over the unit sphere of a random $\pm1$ tensor whose order equals the SoS degree $q$. It asks how far the relaxation value can be above the true maximum, with bounds on this ratio from above and from below.

For an order-$d$ tensor $\mathcal{A}\in(\mathbb{R}^n)^{\otimes d}$ ($d\ge2$) write $\mathcal{A}(x)=\langle\mathcal{A},x^{\otimes d}\rangle=\sum_{i_1,\dots,i_d\in[n]}\mathcal{A}[i_1,\dots,i_d]\,x_{i_1}\cdots x_{i_d}$ and $\mathcal{A}_{\max}=\sup_{\|x\|_2=1}\mathcal{A}(x)$. A degree-$q$ pseudo-expectation ($q$ even) is a linear map $\tilde{\mathbb{E}}$ on real polynomials of degree at most $q$ in $x_1,\dots,x_n$ with $\tilde{\mathbb{E}}[1]=1$ and $\tilde{\mathbb{E}}[p^2]\ge0$ for every $p$ of degree at most $q/2$; it respects the constraint $\|x\|_2^q=1$ if $\tilde{\mathbb{E}}[p\cdot(\|x\|_2^q-1)]=0$ for every $p$ with $\deg(p\cdot(\|x\|_2^q-1))\le q$. For even $q\ge d$, the **degree-$q$ SoS relaxation** $\mathrm{SoS}_q(\mathcal{A}(x))$ is the maximum of $\tilde{\mathbb{E}}[\mathcal{A}(x)]$ over degree-$q$ pseudo-expectations respecting $\|x\|_2^q=1$; it satisfies $\mathcal{A}_{\max}\le\mathrm{SoS}_q(\mathcal{A}(x))$ and is computable by a semidefinite program of size $n^{O(q)}$.

A Rademacher entry takes the values $+1$ and $-1$ with probability $1/2$ each. Below, $2^{O(q)}$ and $2^{-O(q)}$ mean $2^{Cq}$ and $2^{-Cq}$, and $O(n)$ and $\Omega(n)$ mean $Cn$ and $cn$, for absolute constants $C,c>0$ that do not depend on $n$ or $q$. A failure probability $n^{-\Omega(1)}$ is at most $n^{-c}$ for such a constant $c>0$.

**Theorem (SoS degree equal to tensor order).** For every even $q$ with $2\le q\le n$, let $\mathcal{A}\in(\mathbb{R}^n)^{\otimes q}$ have independent Rademacher entries. With high probability (failure probability $n^{-\Omega(1)}$; Theorems 5.7 and 5.8 print $1-n^{\Omega(1)}$, an evident sign misprint for $1-n^{-\Omega(1)}$),

$$
2^{-O(q)}\cdot\left(\frac{n}{q}\right)^{q/4-1/2}\le\frac{\mathrm{SoS}_q(\mathcal{A}(x))}{\mathcal{A}_{\max}}\le2^{O(q)}\cdot\left(\frac{n}{q}\right)^{q/4-1/2},
$$

and in the explicit form proved in the body,

$$
\left(\frac{\Omega(n)}{q}\right)^{q/4-1/2}\le\frac{\mathrm{SoS}_q(\mathcal{A}(x))}{\mathcal{A}_{\max}}\le\left(\frac{O(n)}{q}\right)^{q/4-1/2}.
$$

## Expansion

Let $A[I,J]=\mathcal{A}[I\oplus J]$ be the flattening of $\mathcal{A}$. The lower bound constructs, starting from an SoS-symmetrized analogue of the identity matrix, a positive semidefinite, SoS-symmetric moment matrix $\mathsf{M}$ of trace $1$ with $\langle A,\mathsf{M}\rangle\ge2^{-O(q)}n^{q/4}/q^{q/4}$. It defines a pseudo-expectation whose value exceeds the true maximum by the stated factor.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vijay Bhattiprolu, Venkatesan Guruswami, Euiwoong Lee, "Sum-of-Squares Certificates for Maxima of Random Tensors on the Sphere", *APPROX/RANDOM 2017* (RANDOM 2017, LIPIcs), 2017, arXiv:1605.00903v2, https://arxiv.org/abs/1605.00903 (Theorem 1.1; Theorem 5.7 for the lower bound and Theorem 5.8 for the upper bound).
