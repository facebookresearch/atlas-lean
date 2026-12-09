# Mean-square stability of the nonstandard scheme

This page concerns the von Neumann stability analysis, in mean square, of a nonstandard (Mickens-type) finite-difference scheme for the linearized prey equation of a stochastic ratio-dependent predator-prey reaction-diffusion system. It asks whether stability needs a restriction linking the time step and the mesh width.

**Setting.** On a grid $x_j=jh$, $t_k=k\Delta\tau$, approximate the stochastic ratio-dependent predator-prey reaction-diffusion system

$$P_t=\sigma_1P_{xx}+P(a-bP)-\frac{cPQ}{mQ+P}+\eta_1P\dot B_1(t),\qquad Q_t=\sigma_2Q_{xx}-dQ+\frac{fPQ}{mQ+P}+\eta_2Q\dot B_2(t),$$

with independent standard Wiener processes $B_1,B_2$, bounded noise strengths $\eta_1,\eta_2$, homogeneous Neumann boundary conditions and positive initial data.

In this system:

- $P(x,t)$ and $Q(x,t)$ are the prey and predator population densities, and $\sigma_1,\sigma_2>0$ are the diffusion coefficients.
- $a>0$ is the prey intrinsic growth rate, $a/b>0$ the prey carrying capacity, $c>0$ the capturing rate and $m>0$ the half-saturation constant.
- $f>0$ is the conversion rate and $d>0$ the predator death rate.
- $\dot B_i$ is the white noise driving the $i$-th equation, the formal time derivative of $B_i$.

Put $D_1=\sigma_1\Delta\tau/h^2$ and $\Delta B_1^k=B_1((k+1)\Delta\tau)-B_1(k\Delta\tau)$, so $\mathbb E(\Delta B_1^k)^2=\Delta\tau$, where $\mathbb E$ denotes expectation. $P^k_j$ and $Q^k_j$ denote the approximations of $P(x_j,t_k)$ and $Q(x_j,t_k)$.

*Stochastic nonstandard finite differences (Mickens type), prey update:* the diagonal and loss terms move to the new time level,

$$P^{k+1}_j=\frac{D_1(P^k_{j+1}+P^k_{j-1})+(1+a\Delta\tau)P^k_j+\eta_1P^k_j\Delta B_1^k}{1+2D_1+b\Delta\tau P^k_j+c\Delta\tau\,Q^k_j/(mQ^k_j+P^k_j)}.$$

*Linearization.* Dropping the terms $b\Delta\tau P^k_j$ and $c\Delta\tau\,Q^k_j/(mQ^k_j+P^k_j)$ from the denominator gives the linearized prey update

$$(1+2D_1)P^{k+1}_j=D_1(P^k_{j+1}+P^k_{j-1})+(1+a\Delta\tau)P^k_j+\eta_1P^k_j\Delta B_1^k.$$

*Amplification factor.* For a Fourier mode $P^k_j=\hat P^k e^{\iota j\theta}$ with $\theta\in[-\pi,\pi]$ and $\iota$ the imaginary unit, the linearized update gives $\hat P^{k+1}=g\,\hat P^k$. The random factor $g$ is the amplification factor, and $\Delta B_1$ stands for the step's increment $\Delta B_1^k$. The deterministic factor is $g$ with its noise term $\eta_1\Delta B_1/(1+2D_1)$ removed. The scheme is stable in mean square when the growth condition $\mathbb E|g|^2\le1+K\Delta\tau$ holds for all $\theta$, with a constant $K$ independent of $h$ and $\Delta\tau$. Here $\Delta\tau_0>0$ is a fixed largest admissible time step.

**Theorem (corrected bound).** For the linearized prey update and a Fourier mode $e^{\iota j\theta}$, $\theta\in[-\pi,\pi]$, the amplification factor of the nonstandard scheme is $g_{\rm NSFD}=\frac{1+a\Delta\tau+2D_1-4D_1\sin^2\frac{\theta}{2}+\eta_1\Delta B_1}{1+2D_1}$. Hence
$$\mathbb E|g_{\rm NSFD}|^2=\Big(\frac{1+2D_1\cos\theta+a\Delta\tau}{1+2D_1}\Big)^2+\frac{\eta_1^2\Delta\tau}{(1+2D_1)^2}\le 1+K\Delta\tau$$
for every $D_1>0$ and $\Delta\tau\le\Delta\tau_0$, with $K$ depending on $a$, $\eta_1$ and $\Delta\tau_0$ (e.g. $K=2|a|+a^2\Delta\tau_0+\eta_1^2$): the nonstandard scheme is stable in mean square with no restriction linking $\Delta\tau$ and $h$.

**Remark (the bound on the step is needed).** Without a bound on the step no such $K$ exists: at $\theta=0$ the deterministic factor is $(1+2D_1+a\Delta\tau)/(1+2D_1)\to1+a\Delta\tau$ as $D_1\to0$, and $(1+a\Delta\tau)^2>1+K\Delta\tau$ for large $\Delta\tau$ when $a>0$. The paper listed under Sources claims a stronger estimate: it bounds the deterministic factor by $1$ and concludes $\mathbb E|g|^2\le1+|\eta_1|^2\Delta\tau$ for every step. At $\theta=0$ with $a>0$ the deterministic factor equals $1+a\Delta\tau/(1+2D_1)>1$, so that estimate fails. The theorem above keeps the paper's conclusion that no restriction links $\Delta\tau$ and $h$, with the step bounded by $\Delta\tau_0$ and the constant $K$ in place of $|\eta_1|^2$.

## Expansion

The following argument proves the corrected bound. Linearizing the prey update and inserting a single Fourier mode gives the factor above. Because $\Delta B_1^k$ is independent of the current state, the cross term vanishes, so the noise contributes the additive $\eta_1^2\Delta\tau$, divided by $(1+2D_1)^2$. In the nonstandard scheme $|1+2D_1\cos\theta|\le1+2D_1$, so the deterministic factor has modulus at most $1+|a|\Delta\tau/(1+2D_1)\le1+|a|\Delta\tau$ whatever $D_1$ is. Squaring and adding the noise term gives $\mathbb E|g|^2\le1+(2|a|+a^2\Delta\tau+\eta_1^2)\Delta\tau$. The Lax-Richtmyer growth condition $|g|^2\le1+K\Delta\tau$ therefore holds for $\Delta\tau\le\Delta\tau_0$ with no condition on $h$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Yasin MW, Ahmed N, Iqbal MS, Raza A, Rafiq M, Eldin EMT, Khan I. Spatio-temporal numerical modeling of stochastic predator-prey model. *Scientific Reports* 13 (2023). <https://doi.org/10.1038/s41598-023-28324-6> (PMCID: PMC10439196). Theorem 5.
