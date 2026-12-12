# Dobson Harmonic Potential Theorem

For interacting electrons in a harmonic trap driven by a spatially uniform time-dependent force, the exact time-dependent state is an eigenstate rigidly translated along the classical trajectory with a phase and a momentum boost, so the density moves rigidly; the exact exchange-correlation potential must translate with it.

Let $K$ be a real symmetric positive-definite $3\times3$ matrix, $\mathbf F:[t_0,\infty)\to\mathbb R^3$ continuous, and

$$
\hat H(t)=\sum_{i=1}^N\Big[\tfrac12\hat{\mathbf p}_i^2+\tfrac12\mathbf r_i\cdot K\mathbf r_i-\mathbf F(t)\cdot\mathbf r_i\Big]+\hat W,
$$

in atomic units, where $\hat W$ is multiplication by a function of the differences $\mathbf r_i-\mathbf r_j$ only (for example the Coulomb repulsion). Let $\Psi_0$ be an eigenfunction of $\hat H_0=\hat H(t)|_{\mathbf F=0}$ with eigenvalue $E$ and density $n_0$. Let $\mathbf X$ solve the classical equation $\ddot{\mathbf X}=-K\mathbf X+\mathbf F(t)$ with $\mathbf X(t_0)=\dot{\mathbf X}(t_0)=0$, write $\mathbf R=\sum_i\mathbf r_i$, and set $\alpha(t)=-N\int_{t_0}^t\big(\tfrac12|\dot{\mathbf X}|^2-\tfrac12\mathbf X\cdot K\mathbf X\big)ds$.

**Theorem.** (a) The function

$$
\Psi(t)=e^{i\alpha(t)-iE(t-t_0)}\,e^{i\dot{\mathbf X}(t)\cdot\mathbf R}\,\Psi_0\big(\mathbf r_1-\mathbf X(t),\dots,\mathbf r_N-\mathbf X(t)\big)
$$

is the unique strong solution of $i\partial_t\Psi=\hat H(t)\Psi$ with $\Psi(t_0)=\Psi_0$; hence $n(\mathbf r,t)=n_0(\mathbf r-\mathbf X(t))$. (b) Suppose $\Psi_0$ is the ground state, $n_0$ is the density of a nondegenerate Kohn-Sham ground state with exchange-correlation potential $v_{xc,0}$, and the Kohn-Sham evolution starts from that Kohn-Sham ground state. Under the hypotheses of the Runge-Gross theorem for the noninteracting system, the exact time-dependent exchange-correlation potential satisfies $v_{xc}(\mathbf r,t)=v_{xc,0}(\mathbf r-\mathbf X(t))+c(t)$. (c) If the exchange-correlation kernel $f_{xc}$ at $n_0$ exists, then for every frequency $\omega$,

$$
\int f_{xc}(\mathbf r,\mathbf r';\omega)\,\nabla'n_0(\mathbf r')\,d\mathbf r'=\nabla v_{xc,0}(\mathbf r).
$$

## Context

The theorem generalizes Kohn's theorem on cyclotron and center-of-mass modes and provides an exact test of time-dependent approximations: the adiabatic local density approximation passes it, while many frequency-dependent kernels fail it.

## Depends on

None.

## Proof depends on

- [Runge-Gross Theorem](runge-gross-theorem.md)

## Expansion

Conjugation by $e^{i\dot{\mathbf X}\cdot\mathbf R}$ turns $\tfrac12\hat{\mathbf p}_i^2$ into $\tfrac12(\hat{\mathbf p}_i+\dot{\mathbf X})^2$, and $\tfrac12\mathbf r\cdot K\mathbf r=\tfrac12(\mathbf r-\mathbf X)\cdot K(\mathbf r-\mathbf X)+K\mathbf X\cdot\mathbf r-\tfrac12\mathbf X\cdot K\mathbf X$; translation invariance of $\hat W$ and $\hat H_0\Psi_0=E\Psi_0$ then reduce the Schrödinger equation to $\ddot{\mathbf X}=-K\mathbf X+\mathbf F$ (coefficient of $\mathbf R$) and $\dot\alpha=-N(\tfrac12|\dot{\mathbf X}|^2-\tfrac12\mathbf X\cdot K\mathbf X)$ (constant terms). Uniqueness follows because the norm of the difference of two strong solutions of a symmetric time-dependent equation is constant. For (b), the rigidly boosted Kohn-Sham orbitals solve the Kohn-Sham equations with $v_s(\mathbf r,t)=v_{s,0}(\mathbf r-\mathbf X)-\ddot{\mathbf X}\cdot\mathbf r$, reproduce $n$, and Runge-Gross uniqueness identifies this as the Kohn-Sham potential; subtracting the external and Hartree potentials gives the claim. For (c), linearize (b) in $\mathbf X$ and use that $\mathbf X(\omega)$ is arbitrary. Prerequisites are the unitary boost and translation identities on antisymmetric $L^2$, strong-solution uniqueness, and Fourier analysis of the linearized identity.

## Sources

- J. F. Dobson, Harmonic-potential theorem: Implications for approximate many-body theories, Phys. Rev. Lett. 73 (1994) 2244-2247. [doi:10.1103/PhysRevLett.73.2244](https://doi.org/10.1103/PhysRevLett.73.2244)
