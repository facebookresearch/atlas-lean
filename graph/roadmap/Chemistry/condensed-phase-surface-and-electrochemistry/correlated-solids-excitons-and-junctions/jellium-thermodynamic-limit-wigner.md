# Lieb–Narnhofer Thermodynamic Limit and Energy Bounds for Jellium

Quantum jellium, electrons in a uniform neutralizing background, has a thermodynamic limit of its energy per particle at every density, bounded below by $-0.9/r_s$ hartree.

Use Hartree atomic units. For a ball $B\subset\mathbb R^{3}$ and density $\rho>0$ with $N=\rho|B|$ an integer, let the jellium Hamiltonian for $N$ spin-$\tfrac12$ electrons in $B$ (Dirichlet boundary conditions, antisymmetric wavefunctions) be

$$
H_{N,B}=\sum_{i=1}^{N}\Big(-\tfrac12\Delta_i-\int_B\frac{\rho}{|x_i-y|}\,dy\Big)+\sum_{1\le i<j\le N}\frac{1}{|x_i-x_j|}+\frac12\int_B\int_B\frac{\rho^{2}}{|x-y|}\,dx\,dy ,
$$

and let $E_0(N,B)$ be its ground-state energy. Put $r_s=(3/(4\pi\rho))^{1/3}$.

**Theorem.** (i) Along any sequence of balls $B_k$ with radii tending to infinity and $N_k=\rho|B_k|$ integers, the limit

$$
e(r_s)=\lim_{k\to\infty}\frac{E_0(N_k,B_k)}{N_k}
$$

exists, is finite and depends only on $\rho$; the analogous limit of the free energy per particle exists at every positive temperature. (ii) For every $r_s>0$,

$$
e(r_s)\ge-\frac{9}{10\,r_s}\quad\text{hartree},\qquad\text{equivalently}\quad e(r_s)\ge-\frac{1.8}{r_s}\ \text{Ry}.
$$

## Context

Jellium is the reference system behind the local-density approximation of density-functional theory; these bounds establish the stability and extensivity of the uniform electron gas ; Wigner predicted that its low-density energy is dominated by crystalline Coulomb correlation of order $1/r_s$.

## Depends on

None.

## Proof depends on

None.

## Expansion

For (ii), drop the non-negative kinetic energy and bound the classical Coulomb energy of point electrons in the background by replacing each electron with a uniformly charged ball of radius $r_s$: Newton's theorem and positivity of the Coulomb energy of the total smeared charge give the lower bound $-\tfrac{9}{10}N/r_s$. For (i), subadditivity of the energy is obtained by packing a large ball with smaller balls and controlling their interactions with Newton's theorem, which shows that neutral spherically symmetric subsystems do not interact, and the lower bound supplies the uniform control needed for convergence. Prerequisites are Newton's theorem, positive-definiteness of the Coulomb kernel, and the cheese-theorem packing argument.

## Sources

- E. H. Lieb, H. Narnhofer, The thermodynamic limit for jellium, J. Stat. Phys. 12 (1975) 291–310. [doi:10.1007/BF01012066](https://doi.org/10.1007/BF01012066)
- E. Wigner, On the interaction of electrons in metals, Phys. Rev. 46 (1934) 1002–1011. [doi:10.1103/PhysRev.46.1002](https://doi.org/10.1103/PhysRev.46.1002)
