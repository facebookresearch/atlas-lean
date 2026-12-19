# Spherical capillarity free energy of a nucleus

Consider a spherical nucleus of radius $r\ge0$ formed inside a homogeneous host at fixed temperature and pressure. Let the constant bulk free-energy change per unit volume be $\Delta G_v<0$ and the constant isotropic interfacial free energy per unit area be $\gamma>0$. With no strain-energy or compositional-depletion correction, define its **spherical capillarity free energy** $W\colon[0,\infty)\to\mathbb{R}$ by

$$
W(r)=\frac{4}{3}\pi r^3\,\Delta G_v+4\pi r^2\,\gamma,\qquad r\ge0.
$$

The radius $r=0$ represents no nucleus. The coefficients and radius use consistent units: $\Delta G_v$ is energy per volume, $\gamma$ is energy per area, $r$ is length and $W$ is energy. Homogeneity excludes foreign surfaces, impurities and other preferred nucleation sites; isotropy means $\gamma$ does not depend on interface orientation.

## Interpretation and well-definedness

The first term is the volume $\tfrac{4}{3}\pi r^{3}$ of the sphere times the bulk change per unit volume. It is non-positive for every $r \ge 0$ because $\Delta G_v < 0$. The second term is the area $4\pi r^{2}$ of the sphere times the interfacial free energy per unit area. It is non-negative for every $r \ge 0$ because $\gamma > 0$. At the endpoint, $W(0) = 0$, which is the free-energy change of forming no nucleus at all.

The only denominator is the fixed nonzero constant $3$; there is no parameter-dependent denominator.

## Conventions and scope

- **Sign convention.** $W(r)$ is the free energy of the host containing the nucleus minus that of the untransformed host. A negative value of $\Delta G_v$ means bulk transformation lowers the free energy.
- **Notation.** The source writes the interfacial term with $\gamma$ in the displayed formula for $W$ and switches to $\sigma$ in its later formulas. This page writes $\gamma$ throughout; the two symbols denote the same quantity.
- **Scope.** $W$ is a model free-energy function of radius. It is not a nucleation rate, and it does not by itself show that any nucleus grows, since growth is a kinetic question outside this definition. The location and height of the maximum of $W$ on $r \ge 0$ are a separate result and are not part of this definition.

## Remarks

University of Cambridge DoITPoMS, “Nucleation and crystallization” (ice in pure water, displayed work formula): taking the nuclei to be spheres of radius r, it gives the work of forming a nucleus by the displayed formula.

$$
W = {4 \over 3}\pi {r^3}\Delta {G_v} + 4\pi {r^2}\gamma
$$

## Sources

- [University of Cambridge DoITPoMS, Avoidance of Crystallization in Biological Systems teaching and learning package, page "Nucleation and crystallization"](https://www.doitpoms.ac.uk/tlplib/biocrystal/nucleation.php), displayed free-energy formula $W$ for a spherical nucleus (volume term in $\Delta G_v$, surface term in $\gamma$).
