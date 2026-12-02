# Spherical capillarity free energy of a nucleus

The capillarity model gives the free-energy change of forming a spherical nucleus of a new phase inside a homogeneous host. It is a volume term that favours the new phase plus a surface term that opposes it, both written as functions of the nucleus radius.

## Setting and hypotheses

Consider the formation of one nucleus of a new phase inside a homogeneous parent phase. The model assumes all of the following:

- Temperature and pressure are fixed, so both coefficients below are constants.
- The nucleus is a sphere of radius $r$, with $r \ge 0$. The radius $r = 0$ (no nucleus) is included as the endpoint of the domain.
- $\Delta G_v$ is the bulk free-energy change per unit volume of new phase formed, and $\Delta G_v < 0$. In other words, the new phase is thermodynamically favoured in bulk at the given temperature and pressure.
- $\gamma$ is the interfacial free energy per unit area between nucleus and host, and $\gamma > 0$.
- The interface is isotropic: $\gamma$ does not depend on the orientation of the interface.
- The host is homogeneous: there are no foreign surfaces, impurities or other preferred sites.
- No strain-energy term and no compositional-depletion correction is included.

Units: $\Delta G_v$ is an energy per volume, $\gamma$ is an energy per area, $r$ is a length, and $W$ is an energy. Any consistent unit system works.

## Definition

Under the hypotheses above, the **spherical capillarity free energy** of a nucleus is the function $W \colon [0,\infty) \to \mathbb{R}$ given by

$$
W(r) = \frac{4}{3}\pi r^{3}\,\Delta G_v + 4\pi r^{2}\,\gamma, \qquad r \ge 0.
$$

The first term is the volume $\tfrac{4}{3}\pi r^{3}$ of the sphere times the bulk change per unit volume. It is non-positive for every $r \ge 0$ because $\Delta G_v < 0$. The second term is the area $4\pi r^{2}$ of the sphere times the interfacial free energy per unit area. It is non-negative for every $r \ge 0$ because $\gamma > 0$. At the endpoint, $W(0) = 0$, which is the free-energy change of forming no nucleus at all.

The only denominator is the fixed nonzero constant $3$; there is no parameter-dependent denominator.

## Conventions and scope

- **Sign convention.** $W(r)$ is the free energy of the host containing the nucleus minus that of the untransformed host. A negative value of $\Delta G_v$ means bulk transformation lowers the free energy.
- **Notation.** The source writes the interfacial term with $\gamma$ in the displayed formula for $W$ and switches to $\sigma$ in its later formulas. This page writes $\gamma$ throughout; the two symbols denote the same quantity.
- **Scope.** $W$ is a model free-energy function of radius. It is not a nucleation rate, and it does not by itself show that any nucleus grows, since growth is a kinetic question outside this definition. The location and height of the maximum of $W$ on $r \ge 0$ are a separate result and are not part of this definition.

## Depends on

None.

## Proof depends on

None.

## Sources

- [University of Cambridge DoITPoMS, Avoidance of Crystallization in Biological Systems teaching and learning package, page "Nucleation and crystallization"](https://www.doitpoms.ac.uk/tlplib/biocrystal/nucleation.php), displayed free-energy formula $W$ for a spherical nucleus (volume term in $\Delta G_v$, surface term in $\gamma$).
