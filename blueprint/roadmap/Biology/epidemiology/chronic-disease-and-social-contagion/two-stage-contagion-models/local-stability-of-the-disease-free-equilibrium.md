# Local stability of the disease-free equilibrium

This page studies a two-stage contagion model with renewal. In this model a contact with a promoter either makes a susceptible a promoter directly or only weakens them. The page asks when the equilibrium with no promoters is locally stable.

**Model.** A normalized population $S+W+I+R=1$ of susceptibles $S$, weakened individuals $W$, infectious promoters $I$ and inactive individuals $R$ evolves by

$$
\begin{aligned}
S'&=-\beta IS+\gamma W+\eta R, & W'&=(1-\rho)\beta IS-\beta IW-\gamma W,\\
I'&=\beta IW+\rho\beta IS-\alpha I, & R'&=\alpha I-\eta R,
\end{aligned}
$$

with contact rate $\beta>0$, probability $\rho\in(0,1)$ that a contact infects directly (otherwise it weakens), fading rate $\gamma>0$ of weakness, inactivation rate $\alpha>0$ and waning rate $\eta>0$ (second-stage contact rate taken equal to $\beta$). Using $W=1-S-I-R$ gives a three-dimensional system in $(S,I,R)$. Assume $\gamma\ge\alpha$. A disease-free equilibrium is an equilibrium of this system with $I=0$.

**Theorem.** The unique disease-free equilibrium $\mathcal E_0=(1,0,0)$ is locally asymptotically stable if $\mathcal R_0=\rho\beta/\alpha<1$ and unstable if $\mathcal R_0>1$.

## Expansion

At $\mathcal E_0$ the Jacobian has eigenvalues $-\gamma$, $\rho\beta-\alpha$ and $-\eta$, which gives the theorem. The weakened route does not enter because $W=0$ at $\mathcal E_0$, so only direct infections ($\rho\beta$ over an infectious period $1/\alpha$) count in $\mathcal R_0$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

None.

## Sources

- J. Heidecke and M. V. Barbarossa, "When ideas go viral: complex bifurcations in a two-stage transmission model", arXiv:2011.08792 (2020), Section 2, Theorem 2.1, <https://doi.org/10.48550/arXiv.2011.08792>.
