# Turing conditions for mixed grass–forest states

This page concerns the mixed grass–forest equilibria of the nonlocal grass–forest Staver–Levin model with resource limitation on forest growth. It studies the linear growth rate of their Fourier modes and asks under which conditions such a homogeneous state undergoes a Turing (pattern-forming) instability.

**Model.** Let $G \in [0,1]$ be the local proportion of grass at $x \in \mathbb R$, and let $F = 1 - G$ be the proportion of forest trees. Fire spreads from burning grass with kernel $w$, forest seeds disperse with kernel $J_F$, and forest trees compete for resources with kernel $R$. Here $*$ denotes convolution on $\mathbb R$, $(J * G)(x) = \int_{\mathbb R} J(x-y)G(y)\,dy$. The kernels are even probability densities (H1: non-negative with integral $1$; H2: $J(-x) = J(x)$). The forest mortality $\phi$ is a step function (a scaled and shifted Heaviside function) of flammable cover with a threshold in $(0,1)$ (H3), and $\phi'$ is its derivative. The constant $\alpha > 0$ is the strength of forest invasion by seed dispersal, and $r \in (0,1]$ is the resource constraint. With resource limitation on forest growth with competition kernel $R$, the grass–forest subsystem ($F = 1 - G$) reduces to

$$\partial_t G = (1 - G)\,\phi(w * G) - \alpha G\big(1 - J_F * G\big)\Big(1 - \tfrac1r + \tfrac1r R * G\Big).$$

A mixed equilibrium is a constant $\bar G \in (0,1)$ with $\phi(\bar G) = \alpha\bar G\big(1 - \tfrac{1 - \bar G}{r}\big)$. The growth rate $\lambda(\xi)$ is the rate of a perturbation $e^{\lambda t + i\xi x}$ with wave number $\xi \in \mathbb R$ of the linearization at $\bar G$. The Fourier transform of a kernel $J$ is $\hat J(\xi) = \int_{\mathbb R} J(x)e^{i\xi x}\,dx$, which is even, so $\hat J(\xi) = \hat J(|\xi|)$. The coefficients are $C = \alpha\bar G\big(1 - \tfrac{1 - \bar G}{r}\big)$ and $D = -\alpha(1 - \bar G)\big(1 - \tfrac{1 - \bar G}{r}\big) - \phi(\bar G)$. A Turing instability of $\bar G$ is its loss of stability to a perturbation with a non-zero wave number while it is stable in the non-spatial model.

**Theorem.** For a mixed equilibrium $\bar G \in (0,1)$ the dispersion relation is

$$\lambda(\xi) = A\,\hat w(|\xi|) + B\,\hat R(|\xi|) + C\,\hat J_F(|\xi|) + D,$$

with $A = \phi'(\bar G)(1 - \bar G)$ ($= 0$ almost everywhere under (H3)), $B = -\tfrac{\alpha}{r}\bar G(1 - \bar G) < 0$ from resource competition, $C > 0$ from seed dispersal and $D = \lim_{|\xi|\to\infty}\lambda(\xi)$. A Turing instability occurs iff $\lambda(0) = A + B + C + D < 0$, $D < 0$, and $\lambda(\xi) > 0$ for some $\xi \ne 0$. Where $A = 0$ the last condition reads $|B|\big(1 - \hat R(|\xi|)\big) - C\big(1 - \hat J_F(|\xi|)\big) > -\lambda(0)$ for some $\xi \ne 0$: the loss of competition at that wave number must outweigh the loss of dispersal by more than the margin $-\lambda(0)$. This can hold even with $1 - \hat R < 1 - \hat J_F$ when $|B|/C$ is large, so it does not require competition to act over longer distances than seed dispersal.

## Expansion

Linearizing at a homogeneous state and taking Fourier transforms replaces each convolution by multiplication with $\hat J(\xi)$, where $\hat J(0) = 1$, $|\hat J(\xi)| \le 1$, $\hat J$ is even and $\hat J(\xi) \to 0$ (Riemann–Lebesgue). The only destabilizing contribution is the reduction of the competition term $B\hat R(\xi)$ relative to the stabilizing dispersal term $C\hat J_F(\xi)$ at non-zero wave numbers. Numerical continuation shows these pattern-forming bifurcations are subcritical, so stable heterogeneous savanna–forest mosaics appear before the homogeneous state loses stability, with hysteresis. Patterns persist over a range of relative length scales of seed dispersal and competition.

## Sources

- D. Patterson, S. Levin, A. C. Staver, J. Touboul, "Pattern formation in mesic savannas", Bulletin of Mathematical Biology 86 (2023) 3, Sect. 3.1, Eq. (9) and conditions (i.)–(iii.), <https://doi.org/10.1007/s11538-023-01231-7>, PMCID PMC10682166.
