# Endemic equilibria in the forward case

This page studies a two-stage contagion model with renewal when the probability of direct infection is above the critical value that separates forward and backward bifurcation. It asks how many endemic equilibria exist as the basic reproduction number varies.

**Model.** A normalized population $S+W+I+R=1$ of susceptibles $S$, weakened individuals $W$, infectious promoters $I$ and inactive individuals $R$ evolves by

$$
\begin{aligned}
S'&=-\beta IS+\gamma W+\eta R, & W'&=(1-\rho)\beta IS-\beta IW-\gamma W,\\
I'&=\beta IW+\rho\beta IS-\alpha I, & R'&=\alpha I-\eta R,
\end{aligned}
$$

with contact rate $\beta>0$, probability $\rho\in(0,1)$ that a contact infects directly (otherwise it weakens), fading rate $\gamma>0$ of weakness, inactivation rate $\alpha>0$ and waning rate $\eta>0$ (second-stage contact rate taken equal to $\beta$). Using $W=1-S-I-R$ gives a three-dimensional system in $(S,I,R)$. Assume $\gamma\ge\alpha$ and set $\kappa=1+\alpha/\eta$. The disease-free equilibrium is $\mathcal E_0=(1,0,0)$, the basic reproduction number is $\mathcal R_0=\rho\beta/\alpha$, and

$$
\rho^*=\frac{-\alpha+\sqrt{\alpha\gamma\kappa}}{\gamma\kappa-\alpha}.
$$

An endemic equilibrium is an equilibrium with $I\ne0$. At such an equilibrium $R=\alpha I/\eta$ and $S=\frac{\gamma(1-\kappa I)+\alpha I}{\beta I+\gamma}$, and $I$ is a root of

$$
\Phi(I)=\beta\kappa I^2+b(\beta)I+c(\beta),\qquad b(\beta)=\alpha(2-\rho)+\rho\gamma\kappa-\beta,\qquad c(\beta)=\gamma\Bigl(\frac{\alpha}{\beta}-\rho\Bigr).
$$

Its roots are $I_\pm=\frac{1}{2\beta\kappa}\bigl[\beta-\rho\gamma\kappa-\alpha(2-\rho)\pm\sqrt{\Delta}\bigr]$, where $\Delta$ is the discriminant of $\Phi$. The endemic equilibrium whose $I$-component is the positive root $I_+$ is written $\mathcal E_+$.

**Theorem.** If $\rho^*<\rho<1$, there is no endemic equilibrium for $\mathcal R_0\le1$ and a unique one $\mathcal E_+$ for $\mathcal R_0>1$, born stable at $\mathcal R_0=1$.

## Expansion

Eliminating $S$ and $R=\alpha I/\eta$ reduces endemic equilibria to the positive roots of a quadratic $\Phi(I)=a I^2+b(\beta)I+c(\beta)$ (with $a=\beta\kappa$), with $c<0\iff\mathcal R_0>1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Bifurcation direction in two-stage contagion](bifurcation-direction-in-two-stage-contagion.md)

## Sources

- J. Heidecke and M. V. Barbarossa, "When ideas go viral: complex bifurcations in a two-stage transmission model", arXiv:2011.08792 (2020), Section 2, Theorem 2.3, <https://doi.org/10.48550/arXiv.2011.08792>.
