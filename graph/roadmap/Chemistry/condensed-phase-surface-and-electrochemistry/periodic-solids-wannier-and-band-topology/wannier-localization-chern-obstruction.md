# Brouder–Panati–Calandra–Mourougane–Marzari Topological Obstruction to Localized Wannier Functions

An isolated family of Bloch bands admits exponentially localized composite Wannier functions exactly when its Bloch bundle is trivial; in dimension at most three this means all Chern numbers vanish, which time-reversal symmetry guarantees.

Let $d \in \{1,2,3\}$, let $\Gamma \subset \mathbb{R}^d$ be a lattice with dual lattice $\Gamma^{\ast}$, and let $H = (-i\nabla - A)^2 + V$ on $L^2(\mathbb{R}^d)$, where the scalar potential $V$ is real, bounded and $\Gamma$-periodic and the vector potential $A$ is real, bounded, continuously differentiable with bounded derivatives, and $\Gamma$-periodic. Let $\sigma_0 \subset \sigma(H)$ be a compact part of the spectrum separated from $\sigma(H) \setminus \sigma_0$ by gaps, let $P$ be the spectral projection of $H$ onto $\sigma_0$, and let $P(k)$, $k \in \mathbb{R}^d$, be its Bloch–Floquet fibers, of constant finite rank $m \ge 1$. The fibers satisfy $P(k + \lambda) = \tau_{\lambda} P(k) \tau_{\lambda}^{-1}$ for $\lambda \in \Gamma^{\ast}$, with $(\tau_{\lambda}u)(x) = e^{-i\lambda\cdot x}u(x)$, and therefore define a rank-$m$ complex vector bundle $\mathcal{E}_P$ over the torus $\mathbb{T}^{d}_{\ast} = \mathbb{R}^d/\Gamma^{\ast}$, the Bloch bundle.

A composite set of Wannier functions for $P$ is a family $w_1, \dots, w_m \in L^2(\mathbb{R}^d)$ such that $\{w_a(\cdot - \gamma) : 1 \le a \le m,\ \gamma \in \Gamma\}$ is an orthonormal basis of $\operatorname{Ran} P$. It is exponentially localized if there is $\beta > 0$ with $\int_{\mathbb{R}^d} e^{2\beta\lvert x \rvert}\lvert w_a(x) \rvert^2 dx < \infty$ for every $a$.

For coordinate directions $1 \le i < j \le d$ with respect to a basis of $\Gamma^{\ast}$, let $\mathbb{T}_{ij}$ be the corresponding 2-torus in $\mathbb{T}^{d}_{\ast}$ and define the Chern numbers

$$
C_{ij}(P) = \frac{1}{2\pi i} \int_{\mathbb{T}_{ij}} \operatorname{Tr}\big(P(k)\,[\partial_{k_i}P(k), \partial_{k_j}P(k)]\big)\, dk_i\, dk_j \in \mathbb{Z}.
$$

Then the following are equivalent:

1. there exists an exponentially localized composite set of Wannier functions for $P$;
2. the Bloch bundle $\mathcal{E}_P$ is trivial;
3. $C_{ij}(P) = 0$ for all $1 \le i < j \le d$.

Moreover, if $H$ is time-reversal symmetric, meaning that there is an antiunitary operator $\Theta$ on $L^2(\mathbb{R}^d)$ with $\Theta H = H \Theta$ and $\Theta e^{i\lambda \cdot x} = e^{-i\lambda\cdot x}\Theta$ for all $\lambda \in \Gamma^{\ast}$ (for instance $A = 0$ and $\Theta$ complex conjugation), then all $C_{ij}(P)$ vanish, and hence exponentially localized composite Wannier functions exist.

## Context

Localized Wannier orbitals underlie chemical bonding analysis in solids, maximally localized Wannier functions and linear-scaling electronic structure. This theorem identifies the exact topological obstruction: ordinary time-reversal-symmetric insulators are always localizable, whereas Chern insulators and quantum Hall systems are not.

## Depends on

None.

## Proof depends on

- [Bloch–Floquet Decomposition and Thomas Absolute Continuity of Periodic Schrödinger Spectra](periodic-schrodinger-absolute-continuity.md)

## Expansion

The implication from (1) to (2) uses that the Bloch–Floquet transforms of exponentially localized Wannier functions are analytic $\tau$-equivariant orthonormal frames of $\operatorname{Ran} P(k)$, hence a global continuous frame. Conversely, by the Oka–Grauert principle a continuously trivial analytic bundle is analytically trivial on a complex neighborhood of the real torus, and the Paley–Wiener theorem turns an analytic equivariant frame into exponentially decaying Wannier functions. The equivalence of (2) and (3) uses that for CW complexes of dimension at most three, complex vector bundles are classified up to isomorphism by the first Chern class in $H^2(\mathbb{T}^{d}_{\ast};\mathbb{Z})$, which is detected by the integrals over the coordinate 2-tori through the Chern–Weil formula. Time-reversal symmetry gives $P(-k) = \Theta P(k) \Theta^{-1}$, which forces $C_{ij}(P) = -C_{ij}(P)$. Prerequisites include the Bloch bundle construction, Chern–Weil theory on tori, the low-dimensional classification of complex vector bundles, the Oka–Grauert principle or an explicit analytic-smoothing substitute, and Paley–Wiener estimates for vector-valued Fourier series.

## Sources

- [C. Brouder, G. Panati, M. Calandra, C. Mourougane, N. Marzari, Exponential localization of Wannier functions in insulators, Phys. Rev. Lett. 98 (2007) 046402](https://doi.org/10.1103/PhysRevLett.98.046402)
- [G. Panati, Triviality of Bloch and Bloch–Dirac bundles, Ann. Henri Poincaré 8 (2007) 995–1011](https://doi.org/10.1007/s00023-007-0326-8)
