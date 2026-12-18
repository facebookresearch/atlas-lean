# Wigner-Eisenbud R-Matrix Theorem

When all interactions are confined inside radius $a$, the R-matrix built from the internal eigenstates with fixed boundary conditions is a real-symmetric matrix Herglotz function with simple real poles, and it determines the unitary symmetric S-matrix by an explicit Cayley-type transform.

Work in units with $\hbar^2/(2\mu)=1$ and equal reduced masses in all $N$ channels (unequal masses rescale each channel). Let $\mathcal{V}(r)=(\mathcal{V}_{cc'}(r))$ be a real symmetric $N\times N$ matrix of bounded measurable functions on $[0,a]$, vanishing for $r>a$, let $l_c\ge0$ be integers and $E_c$ real thresholds. Let $H$ act on $\mathbb{C}^N$-valued functions on $(0,a)$ by

$$
(Hu)_c=-u_c''+\left(\frac{l_c(l_c+1)}{r^2}+E_c\right)u_c+\sum_{c'}\mathcal{V}_{cc'}u_{c'},
$$

with regularity $u_c(r)=O(r^{l_c+1})$ at $0$ and the boundary conditions $a\,u_c'(a)=b_c\,u_c(a)$ for fixed real numbers $b_c$. Then:

1. $H$ is self-adjoint on $L^2((0,a);\mathbb{C}^N)$ with compact resolvent; it has real eigenvalues $E_\lambda\to\infty$ and a real orthonormal eigenbasis $X_\lambda$. Put $\gamma_{\lambda c}=a^{-1/2}X_{\lambda c}(a)$.

2. The series

    $$
    R_{cc'}(E)=\sum_{\lambda}\frac{\gamma_{\lambda c}\,\gamma_{\lambda c'}}{E_\lambda-E}
    $$

    converges for $E\notin\{E_\lambda\}$ and defines a meromorphic matrix function with only simple poles, all real, with residue matrices $-\gamma_\lambda\gamma_\lambda^T$ of rank at most one. For real $E$ the matrix $R(E)$ is real symmetric, and $\operatorname{Im}R(E)$ is positive semidefinite whenever $\operatorname{Im}E>0$.

3. Every solution $u$ of $(Hu)_c=Eu_c$ on $(0,a)$, regular at $0$, satisfies $u(a)=R(E)\left(a\,u'(a)-B\,u(a)\right)$ with $B=\operatorname{diag}(b_c)$.

4. Suppose $E>\max_cE_c$ is not an eigenvalue $E_\lambda$, so all channels are open with $k_c=\sqrt{E-E_c}>0$. Let $O_c(r)$ be the outgoing free solution with $O_c(r)\sim e^{i(k_cr-l_c\pi/2)}$, $I_c=\overline{O_c}$, and define diagonal matrices $O=\operatorname{diag}(k_c^{-1/2}O_c(a))$, $I=\overline{O}$ and $L=\operatorname{diag}(aO_c'(a)/O_c(a))$. Then $1-R(L-B)$ is invertible, and the S-matrix defined by the external solutions $u=I-OS$ (columns indexed by incident channel) is

$$
S=O^{-1}\left(1-R(L-B)\right)^{-1}\left(1-R(\overline{L}-B)\right)I,
$$

which is unitary and symmetric.

## Context

R-matrix theory partitions configuration space into an interaction region solved once with fixed boundary conditions and a free external region, and underlies R-matrix codes for electron-molecule scattering, photoionization and nuclear reaction analysis.

## Depends on

None.

## Proof depends on

None.

## Expansion

Self-adjointness and compact resolvent follow from Sturm-Liouville theory for a regular (or limit-point at $0$) matrix operator with real separated boundary conditions at $a$. Expanding a solution $u$ of $Hu=Eu$ in the eigenbasis and applying Green's identity gives $(E_\lambda-E)\langle X_\lambda,u\rangle=X_\lambda(a)\cdot(u'(a)-Bu(a)/a)$, which sums to Part 3; convergence of the series uses Weyl asymptotics $E_\lambda\sim\lambda^2$ with bounded surface amplitudes. The Herglotz property is the termwise identity $\operatorname{Im}(E_\lambda-E)^{-1}=\operatorname{Im}E/|E_\lambda-E|^2$. Part 4 substitutes $u=I-OS$ into Part 3 and solves for $S$; invertibility and unitarity use $\operatorname{Im}L$ positive definite and the Wronskian flux identity. Prerequisites are matrix Sturm-Liouville spectral theory, pointwise convergence of eigenfunction expansions at the boundary, and Riccati-Hankel function asymptotics.

## Sources

- E. P. Wigner, L. Eisenbud, Higher Angular Momenta and Long Range Interaction in Resonance Reactions, Phys. Rev. 72, 29-41 (1947): [doi:10.1103/PhysRev.72.29](https://doi.org/10.1103/PhysRev.72.29)
