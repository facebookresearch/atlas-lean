# Agmon–Combes–Thomas exponential decay of molecular bound states

An eigenfunction of a molecular electronic Hamiltonian whose eigenvalue $E$ lies below the essential spectrum, threshold $\Sigma$, decays exponentially: $e^{\alpha|x|}\psi\in L^2$ for every $\alpha<\sqrt{2(\Sigma-E)}$, in atomic units.

Use atomic units. Fix $N\ge1$ electrons and $K$ clamped nuclei with charges $Z_1,\dots,Z_K>0$ at positions $R_1,\dots,R_K\in\mathbb R^3$, and let

$$H=\sum_{i=1}^{N}\Big(-\tfrac12\Delta_{x_i}-\sum_{A=1}^{K}\frac{Z_A}{|x_i-R_A|}\Big)+\sum_{1\le i<j\le N}\frac{1}{|x_i-x_j|},$$

self-adjoint on $H^2(\mathbb R^{3N})$ by the Kato–Rellich theorem; the same statements hold on $L^2(\mathbb R^{3N};(\mathbb C^2)^{\otimes N})$ with spin and on any subspace of prescribed permutation symmetry, which reduces $H$, with $\Sigma$ the bottom of the essential spectrum of the restricted operator. Let $\Sigma=\inf\sigma_{\mathrm{ess}}(H)$; by the HVZ theorem $\Sigma$ is the ground-state energy of the corresponding system with $N-1$ electrons. If $\psi\in\mathcal D(H)$, $\psi\ne0$, $H\psi=E\psi$ and $E<\Sigma$, then for every $\alpha$ with

$$0\le\alpha<\sqrt{2(\Sigma-E)}$$

one has $e^{\alpha|x|}\psi\in L^2(\mathbb R^{3N})$, where $|x|$ is the Euclidean norm on $\mathbb R^{3N}$. No conclusion is claimed for eigenvalues embedded in $[\Sigma,\infty)$, and the rate depends only on the distance from $E$ to the threshold.

## Context

Graduate mathematical physics. Exponential decay of bound states controls exchange effects between separated fragments, justifies the use of exponentially decaying basis functions, and is a standard input in proofs about dispersion forces and the Born–Oppenheimer approximation. Agmon's refinement replaces $\alpha|x|$ by the Agmon distance determined by the thresholds of all cluster decompositions, giving sharper anisotropic bounds.

## Depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Proof depends on

- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)

## Expansion

Combes–Thomas argument: for $a\in\mathbb R^{3N}$ the conjugated operator $H_a=e^{a\cdot x}He^{-a\cdot x}=H+a\cdot\nabla-\frac12|a|^2$ extends to an analytic family of type (A) in $a\in\mathbb C^{3N}$, and for real $a$ an HVZ argument applied to the conjugated cluster Hamiltonians gives $\sigma_{\mathrm{ess}}(H_a)\subset\{z:\operatorname{Re}z\ge\Sigma-\frac12|a|^2\}$. Hence $E$ stays an isolated eigenvalue of $H_{sa}$ for $s\in[0,1]$ when $\frac12|a|^2<\Sigma-E$, its Riesz projector depends analytically on $s$, and $e^{a\cdot x}\psi\in L^2$; applying this to finitely many directions $a$ with $|a|=\alpha'$, $\alpha<\alpha'<\sqrt{2(\Sigma-E)}$, and using $e^{\alpha|x|}\le C\sum_a e^{a\cdot x}$ gives the isotropic bound. Alternatively, Agmon's method uses an IMS localization and a positivity estimate of $H-E$ outside a compact set. A good expansion adds pages for the self-adjointness of $H$, the HVZ theorem with cluster decompositions, analytic perturbation theory of type (A), and IMS localization.

## Sources

- J. M. Combes and L. Thomas, *Asymptotic behaviour of eigenfunctions for multiparticle Schrödinger operators*, Communications in Mathematical Physics 34 (4) (1973) 251–270, <https://doi.org/10.1007/bf01646473>.
- Shmuel Agmon, *Lectures on Exponential Decay of Solutions of Second-Order Elliptic Equations: Bounds on Eigenfunctions of N-Body Schrödinger Operators*, Mathematical Notes 29, Princeton University Press, 1982, Chapter 4, *$L^2$ exponential decay: applications to eigenfunctions of $N$-body Schrödinger operators*, pp. 52–82, <https://doi.org/10.1515/9781400853076>.
- P. D. Hislop and I. M. Sigal, *Introduction to Spectral Theory: With Applications to Schrödinger Operators*, Applied Mathematical Sciences 113, Springer, 1996, Chapter 3, *Exponential Decay of Eigenfunctions*, pp. 27–37, <https://doi.org/10.1007/978-1-4612-0741-2_3>.
