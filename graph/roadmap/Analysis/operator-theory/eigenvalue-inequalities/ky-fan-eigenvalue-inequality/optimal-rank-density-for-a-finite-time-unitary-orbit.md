# Optimal rank density for a finite-time unitary orbit

Let $A$ be self-adjoint, possibly unbounded, on a complex Hilbert space with inner product linear in the second slot. Let $E_A$ be its projection-valued spectral measure, so that $e^{-itA}=\int e^{-it\lambda}\,dE_A(\lambda)$. Let $v$ be a vector and $z(t)=e^{-itA}v$. For $T>0$ and integer $N\ge0$, define the greatest mean-square mass captured by a fixed subspace of dimension at most $N$ during the observation interval, with $P_V$ the orthogonal projection onto $V$:

$$
 C_T(N)=\max_{\dim V\le N}\frac1T\int_0^T\|P_V z(t)\|^2\,dt .
$$

The subspace is fixed **during** $[0,T]$ but may change with $T$. Its optimal captured mass is the sum of the largest $N$ eigenvalues of the orbit covariance $T^{-1}\int_0^T z(t)\langle z(t),\cdot\rangle\,dt$, counted with multiplicity in nonincreasing order and padded with zeros when necessary (the empty sum when $N=0$). Write the scalar spectral measure $\mu(B)=\|E_A(B)v\|^2$ of $v$ as $\mu=w(\lambda)d\lambda+\mu_s$, with $w\ge0$ integrable and $\mu_s$ a finite positive measure singular with respect to Lebesgue measure. For $a\ge0$ put

$$
 F_w(a)=\sup\left\{\int_B w(\lambda)\,d\lambda:B\subset\mathbb R\ \text{Borel},\ |B|\le a\right\},
$$

where $|B|$ is the Lebesgue measure of $B$.

If integers $N(T)\ge0$ satisfy $N(T)/T\to q$ for a finite $q>0$, then

$$
 \lim_{T\to\infty} C_T(N(T))=\mu_s(\mathbb R)+F_w(2\pi q).
$$

The least mean squared distance $\min_{\dim V\le N(T)}T^{-1}\int_0^T\|z(t)-P_Vz(t)\|^2\,dt$ of the orbit to such a subspace therefore tends to $\int w-F_w(2\pi q)$. The singular contribution includes **singular continuous** as well as atomic mass; it does not require a countable carrier. There is some choice $N(T)=o(T)$ whose captured mass tends to $\mu_s(\mathbb R)$. Every sublinear choice has limsup at most this mass, but, when $\mu_s(\mathbb R)>0$, not every such choice captures it.

## Depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Lebesgue decomposition theorem](../../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md)
- [Spectral theorem for compact normal operators](../../spectral-theory/compact-normal-hilbert-basis.md)
- [Prefix sum of a finite real sequence](eig-pref-sum.md)

## Proof depends on

- [Operators determined by square-integrable kernels](../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Finite measures on Polish spaces are inner regular](../../../../MeasureTheory/measures/regular-measures/inner-regularity-of-finite-measures-on-polish-spaces/inner-regular-compact-closed-of-finite.md)
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- A page stating that the orbit covariance $T^{-1}\int_0^Tz(t)\langle z(t),\cdot\rangle\,dt$ is $KK^*$ for the map $K:L^2((0,T),dt/T)\to\mathcal H$ with $(K^*x)(t)=\langle z(t),x\rangle$, and that it is compact, using [Operators determined by square-integrable kernels](../../integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md).
- A page stating that for a compact positive operator the largest sum of $\langle e_j,Re_j\rangle$ over orthonormal families of size at most $N$ is the sum of its $N$ largest eigenvalues, padded with zeros.
- A page stating that $KK^*$ and $K^*K$ have the same positive eigenvalues with the same multiplicities.
- A page stating that $\|Kh\|^2=\int|\hat h|^2\,d\mu$ with $\hat h(\lambda)=T^{-1}\int_0^Th(t)e^{-it\lambda}\,dt$.
- A page stating the bathtub bound: if $0\le p\le1$ and $\int p\,d\lambda\le a$, then $\int pw\,d\lambda\le F_w(a)$.
- A page stating that $F_w$ is continuous on $[0,\infty)$ with $F_w(0)=0$.
- A page stating that, for a finite union $O$ of bounded open intervals, $\sum\{|\hat h_n(\lambda)|^2:2\pi n/T\in O\}\to1$ at every $\lambda\in O$ as $T\to\infty$, with $h_n(t)=e^{2\pi int/T}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), Theorem 5.1(i), printed pp. 145–146, for the strongly continuous unitary group $e^{-itA}$ of a self-adjoint operator.
- The other definitions used are those of the pages linked under `## Depends on`, together with $C_T(N)$, the orbit covariance and $F_w$ as defined above. The main result is derived here.
