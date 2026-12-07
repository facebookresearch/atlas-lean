# Bifurcation direction in two-stage contagion

This page studies a two-stage contagion model with renewal at the threshold where the disease-free equilibrium changes stability. It asks whether the transcritical bifurcation there is forward or backward, and how the answer depends on the probability of direct infection.

**Model.** A normalized population $S+W+I+R=1$ of susceptibles $S$, weakened individuals $W$, infectious promoters $I$ and inactive individuals $R$ evolves by

$$
\begin{aligned}
S'&=-\beta IS+\gamma W+\eta R, & W'&=(1-\rho)\beta IS-\beta IW-\gamma W,\\
I'&=\beta IW+\rho\beta IS-\alpha I, & R'&=\alpha I-\eta R,
\end{aligned}
$$

with contact rate $\beta>0$, probability $\rho\in(0,1)$ that a contact infects directly (otherwise it weakens), fading rate $\gamma>0$ of weakness, inactivation rate $\alpha>0$ and waning rate $\eta>0$ (second-stage contact rate taken equal to $\beta$). Using $W=1-S-I-R$ gives a three-dimensional system in $(S,I,R)$. Assume $\gamma\ge\alpha$ and set $\kappa=1+\alpha/\eta$. The disease-free equilibrium is $\mathcal E_0=(1,0,0)$, and the basic reproduction number is $\mathcal R_0=\rho\beta/\alpha$. The bifurcation parameter is $\beta$, and $\mathcal R_0=1$ holds at $\beta=\alpha/\rho$. Let

$$
\rho^*=\frac{-\alpha+\sqrt{\alpha\gamma\kappa}}{\gamma\kappa-\alpha}.
$$

**Theorem.** If $\rho>\rho^*$ the transcritical bifurcation at $\mathcal R_0=1$ is forward; if $\rho<\rho^*$ it is backward.

## Expansion

Eliminating $S$ and $R=\alpha I/\eta$ reduces endemic equilibria to the positive roots of a quadratic $\Phi(I)=a I^2+b(\beta)I+c(\beta)$, with $a=\beta\kappa$, $b(\beta)=\alpha(2-\rho)+\rho\gamma\kappa-\beta$ and $c(\beta)=\gamma(\alpha/\beta-\rho)$, so that $c<0\iff\mathcal R_0>1$. The sign of $b$ at $\mathcal R_0=1$ decides whether the root leaving $I=0$ is positive for $\mathcal R_0$ slightly above or below $1$. There, $b>0$ is equivalent to $\psi(\rho)=(\gamma\kappa-\alpha)\rho^2+2\alpha\rho-\alpha>0$, i.e. $\rho>\rho^*$. The Castillo-Chavez–Song center-manifold criterion confirms the bifurcation direction.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Local stability of the disease-free equilibrium](local-stability-of-the-disease-free-equilibrium.md)

## Sources

- J. Heidecke and M. V. Barbarossa, "When ideas go viral: complex bifurcations in a two-stage transmission model", arXiv:2011.08792 (2020), Section 2, Theorem 2.2, <https://doi.org/10.48550/arXiv.2011.08792>.
