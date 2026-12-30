# Darwin–Counselman tidal-equilibrium existence and stability theorem

For a given angular momentum vector, a binary has one tidal equilibrium at the critical magnitude and two above it. Stability here means a strict local energy minimum at fixed angular momentum.

Let $G>0$ be the gravitational constant and consider two bodies of masses $m_1,m_2>0$ with constant moments of inertia $C_1,C_2>0$. An admissible state consists of spin vectors $\boldsymbol\omega_1,\boldsymbol\omega_2\in\mathbb R^3$, a unit orbit normal $\hat{\mathbf{h}}\in\mathbb R^3$, a semi-major axis $a>0$ and a signed eccentricity $e\in(-1,1)$. Let $M=m_1+m_2$, $\mu_r=m_1m_2/M$, $n=\sqrt{GM/a^3}$, $C=C_1+C_2$ and $h=\mu_r(GM)^{2/3}$. The total angular momentum and energy are

$$
\mathbf{L}=C_1\boldsymbol\omega_1+C_2\boldsymbol\omega_2+\mu_r\sqrt{GMa(1-e^2)}\,\hat{\mathbf{h}},\qquad E=\frac{1}{2}C_1|\boldsymbol\omega_1|^2+\frac{1}{2}C_2|\boldsymbol\omega_2|^2-\frac{Gm_1m_2}{2a}.
$$

A tidal equilibrium is a critical point of $E$ at fixed $\mathbf{L}$: an admissible state $x$ such that $(E\circ\gamma)'(0)=0$ for every curve $\gamma$ of admissible states defined on $\mathbb R$, differentiable at $0$, with $\gamma(0)=x$ and constant $\mathbf{L}$. Then:

1. Every tidal equilibrium is circular, aligned and synchronous: $e=0$ and $\boldsymbol\omega_1=\boldsymbol\omega_2=n\hat{\mathbf{h}}$, with $n$ solving

    $$
    Cn+hn^{-1/3}=|\mathbf{L}|.
    $$

2. For each nonzero vector $\mathbf{L}_0$, count the equilibria on the level set $\mathbf{L}=\mathbf{L}_0$, assigning count zero to an infinite set of equilibria. With

    $$
    L_{\mathrm{crit}}=4\left(\frac{Ch^3}{27}\right)^{1/4},
    $$

    the count is zero for $|\mathbf{L}_0|<L_{\mathrm{crit}}$, one for $|\mathbf{L}_0|=L_{\mathrm{crit}}$ and two for $|\mathbf{L}_0|>L_{\mathrm{crit}}$.

3. An equilibrium is a strict local minimum of $E$ on its level set of $\mathbf{L}$ if and only if its orbital angular momentum exceeds three times its spin angular momentum, $hn^{-1/3}>3Cn$. If $hn^{-1/3}<3Cn$, the equilibrium is a saddle: every neighborhood on that level set contains admissible states of both lower and higher energy.

## Sources

- G. H. Darwin, On the precession of a viscous spheroid, and on the remote history of the Earth, *Philosophical Transactions of the Royal Society of London* 170 (1879), pp. 447-538, [DOI:10.1098/rstl.1879.0073](https://doi.org/10.1098/rstl.1879.0073), as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 8.1 (The minimum-energy state), pp. 398-402 (not read; unverified).
- C. C. Counselman III, Outcomes of tidal evolution, *The Astrophysical Journal* 180 (1973), pp. 307-314, [DOI:10.1086/151964](https://doi.org/10.1086/151964), credited for parts 1 and 2, as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 8.1 (The minimum-energy state), pp. 398-402 (not read; unverified).
- P. Hut, Stability of tidal equilibrium, *Astronomy and Astrophysics* 92 (1980), pp. 167-170, credited for the stability criterion of part 3, as presented in S. Tremaine, *Dynamics of Planetary Systems*, Princeton Series in Astrophysics, Princeton University Press (2023), Section 8.1 (The minimum-energy state), pp. 398-402 (not read; unverified).
