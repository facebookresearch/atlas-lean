# Many-body Lieb–Thirring kinetic energy inequality

The kinetic energy of any antisymmetric $N$-particle wavefunction with $q$ spin states is bounded below by a constant, independent of $N$, times $q^{-2/d}\int\rho^{1+2/d}$, where $\rho$ is its one-particle density.

Setting. Let $d\ge1$, $q\ge1$ and $N\ge1$. Let $\Psi\in H^1\big((\mathbb R^d\times\{1,\dots,q\})^N\big)$, that is, a function of $(x_1,\sigma_1,\dots,x_N,\sigma_N)$ with $x_i\in\mathbb R^d$ and $\sigma_i\in\{1,\dots,q\}$ whose spin components lie in the Sobolev space $H^1(\mathbb R^{dN})$, be antisymmetric under every simultaneous permutation of the pairs $(x_i,\sigma_i)$, and satisfy $\sum_{\sigma}\int|\Psi|^2=1$. Its kinetic energy (in units with $\hbar^2/2m=1$) and one-particle density are

$$T[\Psi]=\sum_{\sigma_1,\dots,\sigma_N}\int_{\mathbb R^{dN}}\sum_{i=1}^N|\nabla_{x_i}\Psi|^2\,dx,\qquad \rho_\Psi(x)=N\sum_{\sigma_1,\dots,\sigma_N}\int_{\mathbb R^{d(N-1)}}|\Psi(x,\sigma_1,x_2,\sigma_2,\dots,x_N,\sigma_N)|^2\,dx_2\cdots dx_N,$$

so that $\int\rho_\Psi=N$.

Theorem. For every $d\ge1$ there is a constant $K_d > 0$, depending only on $d$, such that for all $q$, $N$ and all such $\Psi$,

$$T[\Psi]\ \ge\ K_d\,q^{-2/d}\int_{\mathbb R^d}\rho_\Psi(x)^{1+2/d}\,dx.$$

## Context

Graduate/research. The constant does not depend on $N$; this uniformity, which fails without antisymmetry, is the analytic form of the Pauli principle used in the proof of the [stability of matter](../../Physics/quantum-mechanics/stability-of-matter-and-coulomb-spectra/dyson-lenard-lieb-thirring-stability-of-matter.md). For a Slater determinant of orthonormal functions $u_1,\dots,u_N$ without spin the inequality reduces to the [Lieb–Thirring kinetic energy inequality for orthonormal families](lieb-thirring-kinetic.md). Lundholm states the spinless case as Theorem 6.3 and the case of $q$ spin states as Corollary 6.8, with the same constant $K_d$ as for orthonormal families; Lieb and Seiringer present the kinetic energy inequalities in Chapter 4. In three dimensions with kinetic energy $-\frac12\Delta$ the bound reads $\langle\Psi,\sum_i-\frac12\Delta_i\Psi\rangle\ge\frac12K_3q^{-2/3}\int\rho_\Psi^{5/3}$.

## Depends on

None.

## Proof depends on

- [Lieb–Thirring kinetic energy inequality](lieb-thirring-kinetic.md)

## Expansion

Form the one-particle density matrix $\gamma_\Psi$ of $\Psi$, a trace-class operator on $L^2(\mathbb R^d;\mathbb C^q)$ with $0\le\gamma_\Psi\le1$, $\operatorname{tr}\gamma_\Psi=N$, density $\rho_\Psi$ and $\operatorname{tr}(-\Delta\gamma_\Psi)=T[\Psi]$. By duality the kinetic inequality for density matrices with $0\le\gamma\le1$ is equivalent to the Lieb–Thirring bound $\sum_k|\lambda_k(-\Delta+V)|\le L_d\int V_-^{1+d/2}$ on the negative eigenvalues of Schrödinger operators, and that bound follows from the inequality for orthonormal families (Lundholm, Theorem 6.4 and Corollary 6.6). Counting the $q$ spin states multiplies $L_d$ by $q$, which gives the factor $q^{-2/d}$ (Lundholm, Corollary 6.8). Missing prerequisites: one-particle density matrices of antisymmetric wavefunctions and the bound $0\le\gamma_\Psi\le1$, Schrödinger operators $-\Delta+V$ on $L^2(\mathbb R^d)$ with their negative eigenvalues, the duality between the kinetic and the eigenvalue forms, and the extension of the orthonormal inequality from smooth compactly supported functions to $H^1$.

## Sources

- Elliott H. Lieb and Walter E. Thirring, *Bound for the Kinetic Energy of Fermions Which Proves the Stability of Matter*, Physical Review Letters 35 (1975), no. 11, 687–689. <https://doi.org/10.1103/physrevlett.35.687>
- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2009, Chapter 4 (Lieb–Thirring and Related Inequalities, pp. 62–88). <https://doi.org/10.1017/cbo9780511819681>
- Douglas Lundholm, *Methods of modern mathematical physics: Uncertainty and exclusion principles in quantum mechanics*, lecture notes, arXiv:1805.03063v1 (8 May 2018), §6.1, Theorem 6.1, Theorem 6.3, Theorem 6.4, Corollary 6.6 and Corollary 6.8. <https://arxiv.org/abs/1805.03063v1>
