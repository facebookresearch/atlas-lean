# Darwin–Counselman tidal-equilibrium existence and stability theorem

A tidally dissipating binary has an equilibrium only if its angular momentum exceeds a critical value, and an equilibrium is stable exactly when the orbital angular momentum exceeds three times the spin angular momentum.

Let two bodies of masses $m_1,m_2$ with constant moments of inertia $C_1,C_2$ and spin vectors $\boldsymbol\omega_1,\boldsymbol\omega_2$ move on a Keplerian orbit with semi-major axis $a$, eccentricity $e\in[0,1)$ and unit orbit normal $\hat{\mathbf{h}}$. Let $M=m_1+m_2$, $\mu_r=m_1m_2/M$, $n=\sqrt{GM/a^3}$, $C=C_1+C_2$ and $h=\mu_r(GM)^{2/3}$. The total angular momentum and energy are

$$
\mathbf{L}=C_1\boldsymbol\omega_1+C_2\boldsymbol\omega_2+\mu_r\sqrt{GMa(1-e^2)}\,\hat{\mathbf{h}},\qquad E=\frac{1}{2}C_1|\boldsymbol\omega_1|^2+\frac{1}{2}C_2|\boldsymbol\omega_2|^2-\frac{Gm_1m_2}{2a}.
$$

Tidal dissipation decreases $E$ at fixed $\mathbf{L}$, and the tidal equilibria are the critical points of $E$ on a level set of $\mathbf{L}$. Then:

1. Every tidal equilibrium is circular, aligned and synchronous: $e=0$ and $\boldsymbol\omega_1=\boldsymbol\omega_2=n\hat{\mathbf{h}}$, with $n$ solving

    $$
    Cn+hn^{-1/3}=|\mathbf{L}|.
    $$

2. Equilibria exist if and only if

    $$
    |\mathbf{L}|\ge L_{\mathrm{crit}}=4\left(\frac{Ch^3}{27}\right)^{1/4},
    $$

    there being exactly one when equality holds and exactly two when the inequality is strict.

3. An equilibrium is a strict local minimum of $E$ on the level set, hence stable, if and only if its orbital angular momentum exceeds three times its spin angular momentum, $hn^{-1/3}>3Cn$; the other equilibrium is a saddle and is unstable.

## Depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Proof depends on

- [Vis-viva equation](../../../Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Sources

- G. H. Darwin, On the precession of a viscous spheroid, and on the remote history of the Earth, *Philosophical Transactions of the Royal Society of London* 170 (1879), pp. 447-538, [DOI:10.1098/rstl.1879.0073](https://doi.org/10.1098/rstl.1879.0073), as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 8.1 (The minimum-energy state), pp. 398-402 (not read; unverified).
- C. C. Counselman III, Outcomes of tidal evolution, *The Astrophysical Journal* 180 (1973), pp. 307-314, [DOI:10.1086/151964](https://doi.org/10.1086/151964), credited for parts 1 and 2, as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 8.1 (The minimum-energy state), pp. 398-402 (not read; unverified).
- P. Hut, Stability of tidal equilibrium, *Astronomy and Astrophysics* 92 (1980), pp. 167-170, credited for the stability criterion of part 3, as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 8.1 (The minimum-energy state), pp. 398-402 (not read; unverified).
