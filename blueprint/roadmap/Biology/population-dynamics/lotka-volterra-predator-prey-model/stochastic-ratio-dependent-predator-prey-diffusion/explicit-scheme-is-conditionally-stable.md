# Explicit scheme is conditionally stable

This page concerns the von Neumann stability analysis, in mean square, of the stochastic forward Euler scheme for the linearized equations of a stochastic ratio-dependent predator-prey reaction-diffusion system. It asks what that analysis demands of the ratio between the time step and the squared mesh width.

**Setting.** On a grid $x_j=jh$, $t_k=k\Delta\tau$, approximate the stochastic ratio-dependent predator-prey reaction-diffusion system

$$P_t=\sigma_1P_{xx}+P(a-bP)-\frac{cPQ}{mQ+P}+\eta_1P\dot B_1(t),\qquad Q_t=\sigma_2Q_{xx}-dQ+\frac{fPQ}{mQ+P}+\eta_2Q\dot B_2(t),$$

with independent standard Wiener processes $B_1,B_2$, bounded noise strengths $\eta_1,\eta_2$, homogeneous Neumann boundary conditions and positive initial data.

In this system:

- $P(x,t)$ and $Q(x,t)$ are the prey and predator population densities, and $\sigma_1,\sigma_2>0$ are the diffusion coefficients.
- $a>0$ is the prey intrinsic growth rate, $a/b>0$ the prey carrying capacity, $c>0$ the capturing rate and $m>0$ the half-saturation constant.
- $f>0$ is the conversion rate and $d>0$ the predator death rate.
- $\dot B_i$ is the white noise driving the $i$-th equation, the formal time derivative of $B_i$.

Put $D_i=\sigma_i\Delta\tau/h^2$ and $\Delta B_i^k=B_i((k+1)\Delta\tau)-B_i(k\Delta\tau)$, so $\mathbb E(\Delta B_i^k)^2=\Delta\tau$, where $\mathbb E$ denotes expectation. $P^k_j$ and $Q^k_j$ denote the approximations of $P(x_j,t_k)$ and $Q(x_j,t_k)$.

*Stochastic forward Euler (SFE):*

$$P^{k+1}_j=D_1(P^k_{j+1}+P^k_{j-1})+(1-2D_1)P^k_j+\Delta\tau\,P^k_j(a-bP^k_j)-\Delta\tau\,\frac{cP^k_jQ^k_j}{mQ^k_j+P^k_j}+\eta_1P^k_j\Delta B_1^k,$$

$$Q^{k+1}_j=D_2(Q^k_{j+1}+Q^k_{j-1})+(1-2D_2)Q^k_j-d\Delta\tau\,Q^k_j+f\Delta\tau\,\frac{P^k_jQ^k_j}{mQ^k_j+P^k_j}+\eta_2Q^k_j\Delta B_2^k.$$

*Linearization.* Dropping the quadratic and interaction terms gives the linearized prey update

$$P^{k+1}_j=D_1(P^k_{j+1}+P^k_{j-1})+(1-2D_1+a\Delta\tau)P^k_j+\eta_1P^k_j\Delta B_1^k$$

and the linearized predator update

$$Q^{k+1}_j=D_2(Q^k_{j+1}+Q^k_{j-1})+(1-2D_2-d\Delta\tau)Q^k_j+\eta_2Q^k_j\Delta B_2^k.$$

*Amplification factor.* For a Fourier mode $P^k_j=\hat P^k e^{\iota j\theta}$ with $\theta\in[-\pi,\pi]$ and $\iota$ the imaginary unit, the linearized update gives $\hat P^{k+1}=g\,\hat P^k$. The random factor $g$ is the amplification factor, and $\Delta B_1$ stands for the step's increment $\Delta B_1^k$. The deterministic part of $g$ is $g$ with its noise term $\eta_1\Delta B_1$ removed. The scheme is stable in mean square when the growth condition $\mathbb E|g|^2\le1+K\Delta\tau$ holds for all $\theta$, with a constant $K$ independent of $h$ and $\Delta\tau$.

**Theorem.** For the linearized prey update and a Fourier mode $e^{\iota j\theta}$, $\theta\in[-\pi,\pi]$, the amplification factor of the stochastic forward Euler scheme is $g_{\rm SFE}=1+a\Delta\tau-4D_1\sin^2\tfrac{\theta}{2}+\eta_1\Delta B_1$. Mean-square stability of the explicit scheme requires the deterministic part $|1+a\Delta\tau-4D_1\sin^2(\theta/2)|\le 1+O(\Delta\tau)$ for all $\theta$, which, at the mode $\theta=\pi$, forces the parabolic restriction $D_1\le 1/2+O(\Delta\tau)$; the predator equation gives the same picture with $a$ replaced by $-d$.

## Expansion

Linearizing the prey update and inserting a single Fourier mode gives the factor above. Because $\Delta B_1^k$ is independent of the current state, the cross term vanishes, so the noise contributes the additive $\eta_1^2\Delta\tau$. In the explicit scheme the mode $\theta=\pi$ gives $1-4D_1+a\Delta\tau$, whose modulus exceeds one by an $O(1)$ amount once $D_1>1/2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Yasin MW, Ahmed N, Iqbal MS, Raza A, Rafiq M, Eldin EMT, Khan I. Spatio-temporal numerical modeling of stochastic predator-prey model. *Scientific Reports* 13 (2023). <https://doi.org/10.1038/s41598-023-28324-6> (PMCID: PMC10439196). Theorem 4.
