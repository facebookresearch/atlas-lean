# Resource-limited all-grass state stays stable

This page concerns the grass–forest Staver–Levin model with nonlocal fire spread, seed dispersal and resource competition among forest trees. It asks whether the all-grass state, when it is stable in the non-spatial model, can be destabilized by these spatial interactions.

**Model.** Let $G \in [0,1]$ be the local proportion of grass at $x \in \mathbb R$, and let $F = 1 - G$ be the proportion of forest trees. Fire spreads from burning grass with kernel $w$, forest seeds disperse with kernel $J_F$, and forest trees compete for resources with kernel $R$. Here $*$ denotes convolution on $\mathbb R$, $(J * G)(x) = \int_{\mathbb R} J(x-y)G(y)\,dy$. The kernels are even probability densities (H1: non-negative with integral $1$; H2: $J(-x) = J(x)$). The forest mortality $\phi$ is a step function (a scaled and shifted Heaviside function) of flammable cover with a threshold in $(0,1)$ (H3). The constant $\alpha > 0$ is the strength of forest invasion by seed dispersal, and $r \in (0,1]$ is the resource constraint. With resource limitation on forest growth with competition kernel $R$, the grass–forest subsystem ($F = 1 - G$) reduces to

$$\partial_t G = (1 - G)\,\phi(w * G) - \alpha G\big(1 - J_F * G\big)\Big(1 - \tfrac1r + \tfrac1r R * G\Big).$$

Its non-spatial model is $\dot G = \phi(G)F - \alpha G F(1 - F/r)$ with $F = 1 - G$. The all-grass state is $G \equiv 1$ (so $F \equiv 0$), which is an equilibrium of both models. A kernel $J$ is positive definite when, for all real $x_1, \dots, x_n$, the matrix with entries $J(x_i - x_j)$ is positive semi-definite. For the kernels here this means that the Fourier transform $\hat J(\xi) = \int_{\mathbb R} J(x)e^{i\xi x}\,dx$ is non-negative. The function $\mathbf 1_{[-1,1]}$ is the indicator function of $[-1,1]$.

**Proposition.** With resource limitation and positive definite kernels (non-negative Fourier transforms, e.g. Gaussian, exponential or Cauchy kernels; the source's sufficient condition (H4), a kernel attaining its maximum at $0$, does not suffice: $\tfrac12\mathbf 1_{[-1,1]}$ attains its maximum at $0$ but its Fourier transform $\sin\xi/\xi$ is negative at $\xi = 4$), a stable all-grass state of the non-spatial model remains stable in the spatial model.

## Expansion

Linearizing at a homogeneous state and taking Fourier transforms replaces each convolution by multiplication with $\hat J(\xi)$, where $\hat J(0) = 1$, $|\hat J(\xi)| \le 1$, $\hat J$ is even and $\hat J(\xi) \to 0$ (Riemann–Lebesgue). With a step-function fire response the derivative of $\phi$ vanishes, so fire enters the linearization only through its level. Every Fourier mode then has growth rates dominated by those of the $\xi = 0$ mode, and this gives the result.

## Sources

- D. Patterson, S. Levin, A. C. Staver, J. Touboul, "Pattern formation in mesic savannas", Bulletin of Mathematical Biology 86 (2023) 3, Proposition 2, <https://doi.org/10.1007/s11538-023-01231-7>, PMCID PMC10682166.
