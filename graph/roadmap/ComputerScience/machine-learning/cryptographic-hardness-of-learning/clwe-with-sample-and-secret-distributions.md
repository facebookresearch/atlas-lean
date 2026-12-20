# CLWE with sample and secret distributions

Gupte, Vafa and Vaikuntanathan write CLWE samples with the sample vectors drawn from a distribution $A$ on $\mathbb{R}^n$ and the hidden unit vector drawn from a distribution $\mathcal{S}$ on the unit sphere; with Gaussian vectors and a uniform secret this is the CLWE distribution of Bruna, Regev, Song and Tang.

Let $\mathbb{T}=\mathbb{R}/\mathbb{Z}$, represented by $[0,1)$, and let $S^{n-1}\subset\mathbb{R}^n$ be the set of unit vectors. For $s>0$ let $\rho_s(x)=\exp(-\pi\|x/s\|^2)$ and let $D_s$ be the distribution on $\mathbb{R}$ with density $\rho_s(x)/s$, the Gaussian with mean $0$ and variance $\frac{s^2}{2\pi}$. For a distribution $D$, $D^m$ is the product of $m$ independent copies, so that $D_s^n$ is the distribution on $\mathbb{R}^n$ with density $\rho_s(x)/s^n$, the Gaussian with mean $0$ and covariance $\frac{s^2}{2\pi}I_n$, and $D_1^{n\times m}$ is the law of $m$ independent vectors from $D_1^n$. Then $D_1^n$ is the distribution $D_{\mathbb{R}^n}$ of [Continuous learning with errors (CLWE)](continuous-lwe.md), and $D_\beta$ is its noise distribution $D_{\mathbb{R},\beta}$. $U(X)$ is the uniform distribution on $X$.

**Definition.** Let $n,m\in\mathbb{N}$, $\gamma\in\mathbb{R}$ and $\beta>0$, let $A$ be a distribution on $\mathbb{R}^n$ and $\mathcal{S}$ a distribution on $S^{n-1}$. The distribution $\mathrm{CLWE}(m,A,\mathcal{S},\gamma,\beta)$ on $(\mathbb{R}^n\times\mathbb{T})^m$ is the law of $(a_i,z_i)_{i\le m}$, where $a_1,\dots,a_m\sim A$, one secret $s\sim\mathcal{S}$ and $e_1,\dots,e_m\sim D_\beta$ are drawn independently and

$$
z_i=\gamma\langle a_i,s\rangle+e_i \bmod 1 .
$$

For a fixed secret $s$ and $A$ with density $A(y)$, one sample has density at $(y,z)\in\mathbb{R}^n\times[0,1)$ proportional to

$$
A(y)\sum_{k\in\mathbb{Z}}\rho_\beta\bigl(z+k-\gamma\langle y,s\rangle\bigr).
$$

The integer $n$ is the dimension and $m$ the number of samples. When $\mathcal{S}=U(S^{n-1})$ it is omitted: $\mathrm{CLWE}(m,A,\gamma,\beta)$. The decision problem compares $\mathrm{CLWE}(m,D_1^n,\mathcal{S},\gamma,\beta)$ with $D_1^{n\times m}\times U(\mathbb{T}^m)$, that is $m$ independent vectors from $D_1^n$ with independent uniform labels in $\mathbb{T}$. For $\gamma>0$ the samples of $\mathrm{CLWE}(m,D_1^n,\gamma,\beta)$ are $m$ samples of the CLWE distribution $A_{w,\beta,\gamma}$ for one uniformly random unit vector $w$, so this is decision CLWE with $m$ samples.

## Depends on

- [Continuous learning with errors (CLWE)](continuous-lwe.md)

## Proof depends on

None.

## Sources

- Aparna Gupte, Neekon Vafa, Vinod Vaikuntanathan, "Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures", IEEE FOCS 2022; numbers from arXiv:2204.02550v3: Section 3 (notation, pp. 9–10), Section 3.1 (Gaussians, p. 10) and Section 3.2, Definition 6 (p. 11).
- Joan Bruna, Oded Regev, Min Jae Song, Yi Tang, "Continuous LWE", ACM STOC 2021; numbers from arXiv:2005.09595v2, Section 2.3, Definitions 2.18 (p. 9) and 2.20 (p. 10).
