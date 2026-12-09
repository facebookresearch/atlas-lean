# Positive semidefiniteness of the two-electron integral matrix

Arranged as a matrix indexed by orbital pairs, the real electron-repulsion integrals form a positive semidefinite matrix, because the Coulomb kernel is a positive definite interaction; in particular exchange integrals are nonnegative.

Let $\chi_1,\dots,\chi_n:\mathbb R^3\to\mathbb R$ be real functions with all products $\chi_i\chi_j\in L^1\cap L^{6/5}(\mathbb R^3)$ (true, for example, for Gaussian basis functions). Define the $n^2\times n^2$ matrix indexed by ordered pairs $I=(i,j)$, $L=(k,l)$

$$
V_{IL}=(ij|kl)=\iint\frac{\chi_i(r_1)\chi_j(r_1)\,\chi_k(r_2)\chi_l(r_2)}{|r_1-r_2|}\,dr_1dr_2 .
$$

Then $V$ is real symmetric and positive semidefinite, and $V=LL^{\mathsf T}$ for some real lower-triangular $L$ (a Cholesky factorization with possibly zero pivots). The rows $(i,j)$ and $(j,i)$ coincide, so $V$ is singular whenever $n\ge2$; singularity is routine. **Exchange corollary:** if spin-orbitals $\varphi_i,\varphi_j$ have, for each spin value $s$, transition product $f_s(r)=\overline{\varphi_j(r,s)}\varphi_i(r,s)$ in $L^1\cap L^{6/5}(\mathbb R^3)$, then their exchange integral $K_{ij}$ is defined (its space–spin integral converges absolutely) and $K_{ij}\ge0$.

## Context

Graduate. This underlies the Cholesky and low-rank factorizations of the two-electron tensor used to reduce the cost of classical and quantum simulations of chemistry. For $H^1$ orbitals the product conditions follow from the Sobolev embedding $H^1(\mathbb R^3)\subset L^2\cap L^6$. The spin-summed product alone would not suffice: for $u=c|r|^{-4/3}$ on $0<|r|<1$ (zero outside, normalized), the orthonormal spinors $(u,u)/\sqrt2$ and $(u,-u)/\sqrt2$ have spin-summed product $0$, yet the absolute value of their exchange integrand has infinite integral: over $B_t\times B_t$, with $B_t$ the ball of radius $t$, it is at least $(\int_{B_t}u^2)^2/(2t)$, of order $t^{-1/3}$ as $t\to0$.

## Depends on

- [Coulomb and exchange integrals](coulomb-and-exchange-integrals.md)

## Proof depends on

- [Cholesky decomposition of multivariate genetic and environmental covariance](../../../Biology/quantitative-genetics/kinship-pedigrees-and-resemblance/covariance-between-relatives/classical-twin-design-and-the-ace-model/cholesky-decomposition-of-multivariate-ace-covariance.md)

## Expansion

With the unitary angular-wavenumber Fourier transform $\hat f(k)=(2\pi)^{-3/2}\int e^{-ik\cdot x}f(x)\,dx$, for $f\in L^1\cap L^{6/5}$ one has $D(f,f)=\iint\overline{f(r_1)}f(r_2)|r_1-r_2|^{-1}dr_1dr_2=4\pi\int|\hat f(k)|^2|k|^{-2}dk\ge0$: prove it for Schwartz $f$ from $\widehat{|x|^{-1}}=\sqrt{2/\pi}\,|k|^{-2}$ in this convention, then extend by density using the Hardy–Littlewood–Sobolev inequality $|D(f,g)|\le C\|f\|_{6/5}\|g\|_{6/5}$. Apply it to $f=\sum_{k,l}c_{kl}\chi_k\chi_l$ for the quadratic form. For the corollary, the inequality applied to $|f_s|$ and $|f_{s'}|$ for each pair of spin values makes the defining space–spin integral of $K_{ij}$ absolutely convergent; summing over the spins first then gives $K_{ij}=D(f,f)$ with $f=\sum_sf_s\in L^1\cap L^{6/5}$, hence $K_{ij}\ge0$. A positive semidefinite real matrix has a Cholesky factorization with zero pivots allowed (for example $L$ from the LDL decomposition of $V+\epsilon I$ and a compactness limit $\epsilon\to0$). The semidefinite Cholesky factorization is property 1 of the linked multivariate covariance page (every positive semidefinite matrix is $LL^{\mathsf T}$ with $L$ lower triangular). Missing prerequisites on the graph: the Fourier transform of $|x|^{-1}$ and the Hardy–Littlewood–Sobolev inequality.

## Sources

- Douglas W. O'Neal and Jack Simons, *Application of Cholesky-like Matrix Decomposition Methods to the Evaluation of Atomic Orbital Integrals and Integral Derivatives*, Int. J. Quantum Chem. 36 (1989) 673–688, pp. 673–674, Abstract and Eqs. (1)–(2) (citing N. H. F. Beebe and J. Linderberg, Int. J. Quantum Chem. 12 (1977) 683). Their matrix uses unordered orbital pairs, with $M=N(N+1)/2$ for $N$ basis functions; the ordered-pair matrix on this page repeats the corresponding rows and columns. [simons.hec.utah.edu/papers/131.pdf](https://simons.hec.utah.edu/papers/131.pdf)
- Éric Cancès, Amélie Deleurence and Mathieu Lewin, *A new approach to the modeling of local defects in crystals: the reduced Hartree–Fock case*, Communications in Mathematical Physics 281 (2008) 129–177, DOI [10.1007/s00220-008-0481-x](https://doi.org/10.1007/s00220-008-0481-x). See [arXiv:math-ph/0702071v3](https://arxiv.org/abs/math-ph/0702071v3), Section 1, p. 2, Eq. (1.2), for the Coulomb form on $L^{6/5}(\mathbb R^3)$ and its Fourier representation. Applied to real orbital-pair densities, it gives the nonnegative quadratic form used here. For its use in the complex exchange corollary, first apply the form to the absolute values of the individual spin products to justify absolute convergence, then apply it to the real and imaginary parts of their sum.
