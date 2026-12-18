# Skellam and Kierstead–Slobodkin critical patch size theorem

This node covers the critical patch size theorem of J. G. Skellam (1951) and H. Kierstead and L. B. Slobodkin (1953) for a diffusing population on a bounded habitat patch $\Omega \subset \mathbb{R}^d$ surrounded by a completely hostile exterior. Consider the diffusive logistic equation with homogeneous Dirichlet boundary conditions:

$$
\frac{\partial u}{\partial t} = D\,\Delta u + r\, u\!\left(1 - \frac{u}{K}\right) \quad \text{on } \Omega, \qquad u|_{\partial \Omega} = 0,
$$

with diffusivity $D > 0$, intrinsic growth rate $r > 0$, and carrying capacity $K > 0$. Let $\lambda_1(\Omega) > 0$ be the principal eigenvalue of $-\Delta$ on $\Omega$ with Dirichlet boundary conditions. Then the trivial state $u \equiv 0$ is globally asymptotically stable if $r / D \le \lambda_1(\Omega)$, whereas if $r / D > \lambda_1(\Omega)$ there exists a unique strictly positive steady state $u^* \in C^2(\Omega)$ which is globally asymptotically stable for all nontrivial nonnegative initial data. In one dimension on $\Omega = (0, L)$ (where $\lambda_1 = (\pi / L)^2$), persistence occurs if and only if the patch length exceeds the critical patch size

$$
L_c = \pi\sqrt{\frac{D}{r}}.
$$

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Weak and classical formulation of the Dirichlet diffusive logistic equation on a bounded smooth domain $\Omega \subset \mathbb{R}^d$ and principal Dirichlet eigenvalue $\lambda_1(\Omega)$.
2. Proof of global extinction ($u(t, \cdot) \to 0$) when $r/D \le \lambda_1(\Omega)$ via energy / principal-eigenfunction comparison.
3. Proof of existence, uniqueness, and global attraction of a positive steady state when $r/D > \lambda_1(\Omega)$ via monotone sub-/supersolutions, specializing to $L_c = \pi\sqrt{D/r}$ on $(0, L)$ and $R_c = j_{0,1}\sqrt{D/r}$ on a 2D disk.

## Sources

- J. G. Skellam, "Random dispersal in theoretical populations", *Biometrika* 38 (1951), 196–218.
- H. Kierstead and L. B. Slobodkin, "The size of water masses containing plankton blooms", *Journal of Marine Research* 12 (1953), 141–147.
- R. S. Cantrell and C. Cosner, *Spatial Ecology via Reaction-Diffusion Equations*, Wiley, Chichester, 2003, Chapter 3.
