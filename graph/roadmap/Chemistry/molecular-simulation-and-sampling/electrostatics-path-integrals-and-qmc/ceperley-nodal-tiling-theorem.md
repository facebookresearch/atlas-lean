# Ceperley Tiling Theorem for Fermion Nodal Domains

For a fermionic ground state of a local many-body Hamiltonian, all nodal pockets are images of one another under particle permutations. Consequently, fixed-node diffusion Monte Carlo with exact nodes recovers the exact ground-state energy from walkers started in any single pocket.

Let $n\ge2$ identical spin-polarized fermions move in a domain $\Omega\subseteq\mathbb{R}^d$ (all of $\mathbb{R}^d$, or a box with periodic boundary conditions), so that configurations are $R=(r_1,\dots,r_n)\in\Omega^n$. The permutation group $S_n$ acts by $(\sigma R)_i=r_{\sigma^{-1}(i)}$. Let

$$
\hat H=-\frac{\hbar^2}{2m}\sum_{i=1}^n\Delta_{r_i}+U(R),
$$

where the potential $U$ is real, symmetric under $S_n$, locally bounded on $\Omega^n$ (the hypothesis "reasonable potential"), and such that $\hat H$ restricted to antisymmetric functions is self-adjoint, bounded below, and has a ground state $\Psi_0$. Assume that this antisymmetric ground state is nondegenerate, and choose it real-valued. A nodal pocket is a connected component of $\{R\in\Omega^n:\Psi_0(R)\ne0\}$.

**Theorem.** (a) For any nodal pocket $\mathcal{N}$, every nodal pocket of $\Psi_0$ is of the form $\sigma\mathcal{N}$ for some $\sigma\in S_n$:

$$
\{R:\Psi_0(R)\ne0\}=\bigcup_{\sigma\in S_n}\sigma\mathcal{N}\quad\text{up to a null set}.
$$

(b) Let $E_0$ be the ground-state energy and $E_{\mathcal{N}}$ the lowest Dirichlet eigenvalue of $\hat H$ on the pocket $\mathcal{N}$. Then $E_{\mathcal{N}}=E_0$, and the restriction of $\Psi_0$ to $\mathcal{N}$ is the corresponding Dirichlet ground state. Hence fixed-node diffusion Monte Carlo with the exact nodal surface, started from any population supported in a single pocket, has asymptotic growth estimator equal to $E_0$.

## Context

Fixed-node diffusion Monte Carlo is the workhorse method for accurate fermionic electronic structure. The tiling theorem guarantees that its only source of bias is the error in the nodal surface, so sampling one pocket loses nothing.

## Depends on

None.

## Proof depends on

None.

## Expansion

Suppose the pockets do not all tile from $\mathcal{N}$, and let $D=\bigcup_\sigma\sigma\mathcal{N}$ be a proper union of pockets. Define $\Phi=\Psi_0\mathbf{1}_D$; it is antisymmetric because $D$ is permutation invariant and $\Psi_0$ is antisymmetric. Since $\Psi_0$ vanishes on $\partial D$, $\Phi$ lies in the form domain and has the same energy $E_0$, so it is also an antisymmetric ground state. But $\Phi$ vanishes on the nonempty open set of pockets outside $D$, where $\Psi_0$ does not, so $\Phi$ and $\Psi_0$ are linearly independent, contradicting nondegeneracy. Part (b) follows because $\Psi_0|_{\mathcal{N}}$ is a sign-definite Dirichlet eigenfunction of the connected pocket, hence (by a Harnack-type positivity argument, which is where local boundedness of $U$ enters) its ground state, and the projector $e^{-\tau(\hat H-E)}$ restricted to the pocket grows at rate $E_{\mathcal{N}}$. Prerequisites: quadratic form domains with Dirichlet conditions on nodal sets, the variational characterization of ground states, Harnack inequalities and positivity of the Dirichlet ground state on a connected open set, and the spectral asymptotics of the restricted diffusion semigroup.

## Sources

- D. M. Ceperley, Fermion nodes, J. Stat. Phys. 63 (1991) 1237-1267. [doi:10.1007/BF01030009](https://doi.org/10.1007/BF01030009)
