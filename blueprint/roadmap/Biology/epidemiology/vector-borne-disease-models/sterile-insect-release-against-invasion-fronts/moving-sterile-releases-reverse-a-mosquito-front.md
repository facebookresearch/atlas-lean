# Moving sterile releases reverse a mosquito front

Sterile males can be released in a zone that moves at a chosen speed, with a density that decays exponentially ahead of the release point. This page asks whether such a release can clear a wild mosquito population from the half-line ahead of the release point despite the hair-trigger effect, and how many sterile males it needs per unit time.

**Model.** On $x\in\mathbb R$, let $E$ be the aquatic stage, $F$ adult females, $M$ fertile adult males and $M_s$ sterile males released at rate $\Lambda(t,x)$:

$$\partial_tE = \beta F\Big(1 - \frac EK\Big) - (\nu_E + \mu_E)E, \qquad \partial_tF - D\partial_{xx}F = r\nu_EE\,\frac{M}{M + \gamma M_s} - \mu_FF,$$

$$\partial_tM - D\partial_{xx}M = (1-r)\nu_EE - \mu_MM, \qquad \partial_tM_s - D\partial_{xx}M_s = \Lambda(t,x) - \mu_sM_s,$$

with birth rate $\beta$, carrying capacity $K$, emergence rate $\nu_E$, death rates $\mu_E,\mu_F,\mu_M,\mu_s$, female fraction $r\in(0,1)$, diffusion $D$, and competitiveness $\gamma$ of sterile males. The initial data are $(E,F,M)(0,x) = (E^0,F^0,M^0)(x)$, and $\mathbb R_+$ is the half-line $x\ge0$. The **basic offspring number** is

$$\mathcal R = \frac{\beta r\nu_E}{\mu_F(\nu_E + \mu_E)}.$$

If $\mathcal R > 1$ the uncontrolled system has the positive equilibrium $E^\ast = K\frac{\beta r\nu_E - \mu_F(\nu_E+\mu_E)}{\beta r\nu_E}$, $F^\ast = K\frac{\beta r\nu_E - \mu_F(\nu_E+\mu_E)}{\beta\mu_F}$, $M^\ast = K\frac{1-r}{r}\frac{\beta r\nu_E - \mu_F(\nu_E+\mu_E)}{\beta\mu_M}$.

**Theorem.** (Front reversal by a moving release.) If $\mathcal R > 1$, $0\le(E^0,F^0,M^0)\le(E^\ast,F^\ast,M^\ast)$ and the initial population vanishes on $\mathbb R_+$, then for every speed $c\le0$ there are $A,\eta > 0$ such that the release $\Lambda(t,x) = 0$ for $x - ct\le0$ and $\Lambda(t,x) = Ae^{-\eta(x-ct)}$ for $x - ct > 0$ gives $\lim_{t\to\infty}\sup_{x > ct}\max(E,F,M)(t,x) = 0$. The total number released per unit time is the finite amount $A/\eta$. For $c<0$, the cleared half-line $\{x > ct\}$ has a boundary that moves towards $-\infty$ at speed $|c|$. For $c=0$, the conclusion concerns the fixed half-line $\{x > 0\}$.

## Expansion

The sterile males make the female recruitment term decreasing in $M_s$, which breaks cooperativity, but monotonicity in the control is enough for a comparison principle. In the moving frame $z = x - ct$, a scalar toy model with an Allee-type term created by the sterile-male fraction admits an exponential super-solution equal to the equilibrium for $z < 0$ and decaying like $e^{\rho z}$, with a negative rate $\rho$, for $z\ge0$. Choosing $A$ large and $\eta$ small makes the release dense enough ahead of the front to dominate, and the comparison principle transfers the construction to the full system, forcing extinction on $\{x > ct\}$.

## Sources

- Alexis Léculier, Nga Nguyen, "A control strategy for Sterile Insect Techniques using exponentially decreasing releases to avoid the hair-trigger effect", arXiv (2022). Section 1.2, Theorem 1. <https://doi.org/10.48550/arXiv.2211.07701>. Published version: Mathematical Modelling of Natural Phenomena 18 (2023), article 25, <https://doi.org/10.1051/mmnp/2023018>; the locator refers to the arXiv version.
