# Endemic equilibria in the backward case

This page studies a two-stage contagion model with renewal when the probability of direct infection is below the critical value that separates forward and backward bifurcation. It asks how many endemic equilibria exist as the basic reproduction number varies, including below one.

**Model.** A normalized population $S+W+I+R=1$ of susceptibles $S$, weakened individuals $W$, infectious promoters $I$ and inactive individuals $R$ evolves by

$$
\begin{aligned}
S'&=-\beta IS+\gamma W+\eta R, & W'&=(1-\rho)\beta IS-\beta IW-\gamma W,\\
I'&=\beta IW+\rho\beta IS-\alpha I, & R'&=\alpha I-\eta R,
\end{aligned}
$$

with contact rate $\beta>0$, probability $\rho\in(0,1)$ that a contact infects directly (otherwise it weakens), fading rate $\gamma>0$ of weakness, inactivation rate $\alpha>0$ and waning rate $\eta>0$ (second-stage contact rate taken equal to $\beta$). Using $W=1-S-I-R$ gives a three-dimensional system in $(S,I,R)$. Assume $\gamma\ge\alpha$ and set $\kappa=1+\alpha/\eta$. The disease-free equilibrium is $\mathcal E_0=(1,0,0)$, the basic reproduction number is $\mathcal R_0=\rho\beta/\alpha$, and

$$
\rho^*=\frac{-\alpha+\sqrt{\alpha\gamma\kappa}}{\gamma\kappa-\alpha},\qquad \mathcal R_C=\rho(2-\rho)-\rho^2\frac{\gamma\kappa}{\alpha}+\frac{2\rho(1-\rho)}{\alpha}\sqrt{\alpha\gamma\kappa}.
$$

An endemic equilibrium is an equilibrium with $I\ne0$. At such an equilibrium $R=\alpha I/\eta$ and $S=\frac{\gamma(1-\kappa I)+\alpha I}{\beta I+\gamma}$, and $I$ is a root of

$$
\Phi(I)=\beta\kappa I^2+b(\beta)I+c(\beta),\qquad b(\beta)=\alpha(2-\rho)+\rho\gamma\kappa-\beta,\qquad c(\beta)=\gamma\Bigl(\frac{\alpha}{\beta}-\rho\Bigr).
$$

Its roots are $I_\pm=\frac{1}{2\beta\kappa}\bigl[\beta-\rho\gamma\kappa-\alpha(2-\rho)\pm\sqrt{\Delta}\bigr]$, where $\Delta$ is the discriminant of $\Phi$. The endemic equilibria whose $I$-components are the positive roots $I_+$ and $I_-$ are written $\mathcal E_+$ and $\mathcal E_-$.

**Theorem.** If $0<\rho<\rho^*$, then there is no endemic equilibrium for $\mathcal R_0<\mathcal R_C$, two endemic equilibria $\mathcal E_\pm$ for $\mathcal R_C\le\mathcal R_0<1$ (coinciding at $\mathcal R_0=\mathcal R_C$, a saddle-node), and a unique one $\mathcal E_+$ for $\mathcal R_0\ge1$; a branch of unstable equilibria $\mathcal E_-$ emerges backward from $\mathcal E_0$ at $\mathcal R_0=1$.

## Expansion

Eliminating $S$ and $R=\alpha I/\eta$ reduces endemic equilibria to the positive roots of a quadratic $\Phi(I)=a I^2+b(\beta)I+c(\beta)$ (with $a=\beta\kappa$), with $c<0\iff\mathcal R_0>1$. $\mathcal R_C$ is where the discriminant of $\Phi$ vanishes.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Bifurcation direction in two-stage contagion](bifurcation-direction-in-two-stage-contagion.md)

## Sources

- J. Heidecke and M. V. Barbarossa, "When ideas go viral: complex bifurcations in a two-stage transmission model", arXiv:2011.08792 (2020), Section 2, Theorem 2.4, <https://doi.org/10.48550/arXiv.2011.08792>.
