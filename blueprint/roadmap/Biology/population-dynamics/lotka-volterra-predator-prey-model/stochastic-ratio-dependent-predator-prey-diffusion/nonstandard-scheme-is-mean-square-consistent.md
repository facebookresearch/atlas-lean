# Nonstandard scheme is mean-square consistent

This page concerns a nonstandard (Mickens-type) finite-difference scheme for a stochastic ratio-dependent predator-prey reaction-diffusion system. It asks whether that scheme approximates the system in the mean-square sense as the space and time steps tend to zero.

**Setting.** On a grid $x_j=jh$, $t_k=k\Delta\tau$, approximate the stochastic ratio-dependent predator-prey reaction-diffusion system

$$P_t=\sigma_1P_{xx}+P(a-bP)-\frac{cPQ}{mQ+P}+\eta_1P\dot B_1(t),\qquad Q_t=\sigma_2Q_{xx}-dQ+\frac{fPQ}{mQ+P}+\eta_2Q\dot B_2(t),$$

with independent standard Wiener processes $B_1,B_2$, bounded noise strengths $\eta_1,\eta_2$, homogeneous Neumann boundary conditions and positive initial data.

In this system:

- $P(x,t)$ and $Q(x,t)$ are the prey and predator population densities, and $\sigma_1,\sigma_2>0$ are the diffusion coefficients.
- $a>0$ is the prey intrinsic growth rate, $a/b>0$ the prey carrying capacity, $c>0$ the capturing rate and $m>0$ the half-saturation constant.
- $f>0$ is the conversion rate and $d>0$ the predator death rate.
- $\dot B_i$ is the white noise driving the $i$-th equation, the formal time derivative of $B_i$.

Put $D_i=\sigma_i\Delta\tau/h^2$ and $\Delta B_i^k=B_i((k+1)\Delta\tau)-B_i(k\Delta\tau)$, so $\mathbb E(\Delta B_i^k)^2=\Delta\tau$, where $\mathbb E$ denotes expectation. $P^k_j$ and $Q^k_j$ denote the approximations of $P(x_j,t_k)$ and $Q(x_j,t_k)$.

*Stochastic nonstandard finite differences (Mickens type):* the diagonal and loss terms move to the new time level,

$$P^{k+1}_j=\frac{D_1(P^k_{j+1}+P^k_{j-1})+(1+a\Delta\tau)P^k_j+\eta_1P^k_j\Delta B_1^k}{1+2D_1+b\Delta\tau P^k_j+c\Delta\tau\,Q^k_j/(mQ^k_j+P^k_j)},\quad Q^{k+1}_j=\frac{D_2(Q^k_{j+1}+Q^k_{j-1})+Q^k_j+f\Delta\tau\,\frac{P^k_jQ^k_j}{mQ^k_j+P^k_j}+\eta_2Q^k_j\Delta B_2^k}{1+2D_2+d\Delta\tau}.$$

The source prints the predator update without the term $Q^k_j$ in its numerator, although its own consistency computation and its linearization of that update contain the term. The term is kept here. Without it, inserting a smooth solution leaves an $O(1)$ residual $Q(x_j,t_k)$ in the truncation error, and the predator scheme is not consistent.

*Operators.* Take a smooth pair $\phi=(\phi_1,\phi_2)$ of functions of $(x,t)$. $L(\phi)$ is the residual of the system over one step at $(x_j,t_k)$ in integrated form. Its components are

$$L_1(\phi)=\phi_1(x_j,t_{k+1})-\phi_1(x_j,t_k)-\int_{t_k}^{t_{k+1}}\Big(\sigma_1\partial_{xx}\phi_1+\phi_1(a-b\phi_1)-\frac{c\phi_1\phi_2}{m\phi_2+\phi_1}\Big)(x_j,s)\,ds-\eta_1\int_{t_k}^{t_{k+1}}\phi_1(x_j,s)\,dB_1(s),$$

$$L_2(\phi)=\phi_2(x_j,t_{k+1})-\phi_2(x_j,t_k)-\int_{t_k}^{t_{k+1}}\Big(\sigma_2\partial_{xx}\phi_2-d\phi_2+\frac{f\phi_1\phi_2}{m\phi_2+\phi_1}\Big)(x_j,s)\,ds-\eta_2\int_{t_k}^{t_{k+1}}\phi_2(x_j,s)\,dB_2(s).$$

$L_h(\phi)$ is the residual of the scheme. Its $i$-th component is $\phi_i(x_j,t_{k+1})$ minus the right-hand side of the update for $P$ ($i=1$) or $Q$ ($i=2$), evaluated with $P^k_{j'}=\phi_1(x_{j'},t_k)$ and $Q^k_{j'}=\phi_2(x_{j'},t_k)$. Here $|\cdot|$ is the Euclidean norm of the pair.

**Theorem.** The stochastic nonstandard finite-difference scheme is consistent with the system in mean square, $\mathbb E|L(\phi)-L_h(\phi)|^2\to0$ for smooth $\phi$ as $h,\Delta\tau\to0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Yasin MW, Ahmed N, Iqbal MS, Raza A, Rafiq M, Eldin EMT, Khan I. Spatio-temporal numerical modeling of stochastic predator-prey model. *Scientific Reports* 13 (2023). <https://doi.org/10.1038/s41598-023-28324-6> (PMCID: PMC10439196). Theorem 3.
