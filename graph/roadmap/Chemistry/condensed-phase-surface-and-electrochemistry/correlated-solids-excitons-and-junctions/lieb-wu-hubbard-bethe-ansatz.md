# Lieb–Wu Exact Ground-State Energy and Mott Gap of the 1D Hubbard Model

The Bethe-ansatz solution of the half-filled one-dimensional Hubbard chain gives its ground-state energy per site as an explicit Bessel-function integral and a charge gap that is strictly positive for every repulsion $U>0$, so there is no Mott transition at finite interaction.

Let $N$ be an even number of sites on a ring and consider the Hubbard Hamiltonian with hopping $t=1$ and on-site repulsion $U>0$,

$$
H_N=-\sum_{j=1}^{N}\sum_{\sigma\in\{\uparrow,\downarrow\}}\left(c^{\dagger}_{j,\sigma}c_{j+1,\sigma}+c^{\dagger}_{j+1,\sigma}c_{j,\sigma}\right)+U\sum_{j=1}^{N}n_{j,\uparrow}n_{j,\downarrow},
$$

with periodic boundary conditions $c_{N+1,\sigma}=c_{1,\sigma}$, fermionic operators $c_{j,\sigma}$ and $n_{j,\sigma}=c^{\dagger}_{j,\sigma}c_{j,\sigma}$. Let $E(M,N)$ be the ground-state energy of $H_N$ with $M$ electrons. Let $J_0$ and $J_1$ be the Bessel functions of the first kind.

**Theorem.** Under the Bethe-ansatz description of the ground state (Lieb–Wu equations with the real ground-state root distribution), the half-filled energy per site has the thermodynamic limit

$$
e_0(U)=\lim_{N\to\infty}\frac{E(N,N)}{N}=-4\int_0^{\infty}\frac{J_0(\omega)J_1(\omega)}{\omega\left(1+e^{\omega U/2}\right)}\,d\omega ,
$$

and the charge gap $\Delta(U)=\lim_{N\to\infty}\left[E(N+1,N)+E(N-1,N)-2E(N,N)\right]$ equals

$$
\Delta(U)=U-4+8\int_0^{\infty}\frac{J_1(\omega)}{\omega\left(1+e^{\omega U/2}\right)}\,d\omega .
$$

Moreover $\Delta(U)>0$ for every $U>0$, while $\Delta(U)\to0$ as $U\to0^{+}$ and $e_0(U)\to-4/\pi$, the free-fermion value. Hence the half-filled chain is insulating for all $U>0$.

## Context

The Lieb–Wu solution is the paradigmatic exact result for strongly correlated electrons and shows that in one dimension an arbitrarily weak repulsion opens a Mott gap at half filling, in contrast to the finite critical interaction suggested by approximate theories.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof writes the eigenstates of $H_N$ with $M$ electrons and $M'$ down spins as nested Bethe-ansatz wavefunctions, whose quasi-momenta $k_j$ and spin rapidities $\lambda_\alpha$ satisfy the Lieb–Wu equations. Taking logarithms and passing to root densities in the thermodynamic limit gives coupled linear integral equations, solved at half filling by Fourier transform; this yields the Bessel integral for $e_0$. Adding or removing one electron shifts the root distributions, and the corresponding chemical potentials $\mu_{\pm}$ give $\Delta=\mu_+-\mu_-$ in closed form. Positivity uses $\int_0^\infty J_1(\omega)\,\omega^{-1}d\omega=1$ and monotonicity of the integrand in $U$. Prerequisites include a rigorous identification of the Bethe state with the true ground state (completeness and the real-root hypothesis), existence and uniqueness of solutions of the Lieb–Wu equations, convergence of root counting functions to densities, and Bessel-integral identities.

## Sources

- E. H. Lieb, F. Y. Wu, Absence of Mott transition in an exact solution of the short-range, one-band model in one dimension, Phys. Rev. Lett. 20 (1968) 1445–1448. [doi:10.1103/PhysRevLett.20.1445](https://doi.org/10.1103/PhysRevLett.20.1445)
- F. H. L. Essler, H. Frahm, F. Göhmann, A. Klümper, V. E. Korepin, The One-Dimensional Hubbard Model, Cambridge University Press (2005), Ch. 6–7. [doi:10.1017/CBO9780511534843](https://doi.org/10.1017/CBO9780511534843)
