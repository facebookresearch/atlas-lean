# Reproduction numbers of the SIRS-V model

This page computes the basic reproduction number of an SIRS epidemic model with a vaccinated compartment whose size is capped by a vaccine-confidence level, and bounds its effective reproduction number by the vaccinated fraction.

**Model (SIRS-$V_\kappa$).** Population fractions $S,I,R,V\ge0$ of susceptible, infected, recovered and vaccinated individuals with $S+I+R+V=1$ evolve by

$$\dot S=-\beta SI-\rho\Bigl(1-\frac V\kappa\Bigr)S+\omega R,\qquad \dot I=\beta SI-\gamma I,$$

$$\dot R=\gamma I-\omega R-\rho\Bigl(1-\frac V\kappa\Bigr)R,\qquad \dot V=\rho\Bigl(1-\frac V\kappa\Bigr)(S+R),$$

with transmission rate $\beta$, recovery rate $\gamma$, waning-immunity rate $\omega$, vaccine roll-out rate $\rho$, all positive, and *vaccine confidence* $\kappa>0$: the vaccinated fraction behaves like a logistic population with carrying capacity $\kappa$, and $1/\kappa$ measures vaccine hesitancy.

**Reproduction numbers.** The only infected compartment is $I$, with $\dot I=f-g$, where $f=\beta SI$ is the rate of new infections and $g=\gamma I$ the rate of leaving $I$. With $F=\partial f/\partial I$ and $G=\partial g/\partial I$ evaluated at full susceptibility ($S\approx1$), the next-generation matrix is $FG^{-1}$ and the *basic reproduction number* $\mathcal{R}_0$ is its spectral radius. The *effective reproduction number* is $\mathcal{R}_t:=S(t)\,\mathcal{R}_0$.

**Lemma.** For the SIRS-$V_\kappa$ model, $\mathcal{R}_0=\beta/\gamma$, and the effective reproduction number satisfies $\mathcal{R}_t\le(1-V(t))\,\beta/\gamma$.

## Sources

- C. H. Leung, M. E. Gibbs, P. E. Paré, *The impact of vaccine hesitancy on epidemic spreading*, arXiv:2109.14000 (Section III, definition of the basic and effective reproduction number). <https://doi.org/10.48550/arXiv.2109.14000> Published version: 2022 American Control Conference (ACC) (2022) 3656–3661, <https://doi.org/10.23919/acc53348.2022.9867327>.
