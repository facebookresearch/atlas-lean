# Natural invasion waves of the mosquito model

A reaction-diffusion model describes a mosquito population on the real line when no sterile males are released. This page asks at which speeds the wild population invades the mosquito-free state as a traveling front.

**Model.** On $x\in\mathbb R$, let $E$ be the aquatic stage, $F$ adult females and $M$ fertile adult males. When the release rate $\Lambda$ of sterile males is zero and no sterile males are present, the system is

$$\partial_tE = \beta F\Big(1 - \frac EK\Big) - (\nu_E + \mu_E)E, \qquad \partial_tF - D\partial_{xx}F = r\nu_EE - \mu_FF, \qquad \partial_tM - D\partial_{xx}M = (1-r)\nu_EE - \mu_MM,$$

with birth rate $\beta$, carrying capacity $K$, emergence rate $\nu_E$, death rates $\mu_E,\mu_F,\mu_M$, female fraction $r\in(0,1)$ and diffusion $D$. The **basic offspring number** is

$$\mathcal R = \frac{\beta r\nu_E}{\mu_F(\nu_E + \mu_E)}.$$

If $\mathcal R > 1$ the uncontrolled system has the positive equilibrium $E^\ast = K\frac{\beta r\nu_E - \mu_F(\nu_E+\mu_E)}{\beta r\nu_E}$, $F^\ast = K\frac{\beta r\nu_E - \mu_F(\nu_E+\mu_E)}{\beta\mu_F}$, $M^\ast = K\frac{1-r}{r}\frac{\beta r\nu_E - \mu_F(\nu_E+\mu_E)}{\beta\mu_M}$. A traveling wave of speed $c$ is a solution of the form $(E,F,M)(t,x) = (E,F,M)(x-ct)$.

**Theorem.** (Natural invasion.) If $\mathcal R > 1$ and $\Lambda\equiv0$, there is a minimal speed $\bar c > 0$ such that for every $c\ge\bar c$ the system has a non-increasing traveling wave $(E,F,M)(x - ct)$ connecting $(E^\ast,F^\ast,M^\ast)$ at $-\infty$ to $(0,0,0)$ at $+\infty$.

## Expansion

Without releases the system is monostable and cooperative on $\{E\le K\}$, so fronts exist for all speeds above a minimal one by the theory of monostable systems; this is the hair-trigger effect.

## Sources

- Alexis Léculier, Nga Nguyen, "A control strategy for Sterile Insect Techniques using exponentially decreasing releases to avoid the hair-trigger effect", arXiv (2022). Section 3.2.1, Theorem 8. <https://doi.org/10.48550/arXiv.2211.07701>. Published version: Mathematical Modelling of Natural Phenomena 18 (2023), article 25, <https://doi.org/10.1051/mmnp/2023018>; the locator refers to the arXiv version.
