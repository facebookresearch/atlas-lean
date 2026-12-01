# Hall coefficient of the Drude model

In the steady state of the Drude model in a magnetic field, a current along one axis requires a transverse electric field $E_y = j_xB/(nq)$, so the Hall coefficient is $R_H = 1/(nq)$ and its sign is the sign of the carriers' charge.

Let carriers of charge $q \ne 0$, mass $m > 0$ and number density $n > 0$ obey the Drude equation of motion with relaxation time $\tau > 0$,

$$
m\frac{d\mathbf v}{dt} = q(\mathbf E + \mathbf v \times \mathbf B) - \frac{m}{\tau}\mathbf v,
$$

in uniform fields $\mathbf E$ and $\mathbf B = B\hat{\mathbf z}$, with current density $\mathbf j = nq\mathbf v$.

**Theorem.** In a steady state ($d\mathbf v/dt = 0$),

$$
\mathbf E = \frac{m}{nq^2\tau}\,\mathbf j - \frac{1}{nq}\,\mathbf j \times \mathbf B.
$$

In particular, if $\mathbf j = j_x\hat{\mathbf x}$ with $j_x \ne 0$, then $E_x = \rho j_x$ with $\rho = m/(nq^2\tau)$ independent of $B$, $E_z = 0$, and $E_y = j_xB/(nq)$, so for $B \ne 0$

$$
R_H := \frac{E_y}{j_xB} = \frac{1}{nq}.
$$

Hence a measured $R_H$ determines the product $nq = 1/R_H$, so the sign of $q$ (as $n > 0$) and, when the carrier charge's magnitude $|q|$ is known, the density $n = 1/(|q|\,|R_H|)$. The single-carrier model predicts no magnetoresistance. With $q = -e$ this is $R_H = -1/(ne)$. Positive measured $R_H$ in some materials lies outside the free-electron picture and needs band theory (holes).

## Depends on

None.

## Proof depends on

None.

## Expansion

Setting the time derivative to zero gives $q(\mathbf E + \mathbf v \times \mathbf B) = m\mathbf v/\tau$; substituting $\mathbf v = \mathbf j/(nq)$ and solving for $\mathbf E$ gives the displayed identity. With $\mathbf j = j_x\hat{\mathbf x}$ and $\hat{\mathbf x} \times \hat{\mathbf z} = -\hat{\mathbf y}$, $\mathbf j \times \mathbf B = -j_xB\,\hat{\mathbf y}$, which gives the components.

## Sources

- TU Delft, *Open Solid State Notes*, chapter "Drude model", section "Analyzing the 'Hall effect' using the Drude model", [course notes](https://solidstate.quantumtinkerer.tudelft.nl/3_drude_model/).
- University of Oxford, Department of Physics, Physics Practical Course, *Lab Scripts* listing, [practical course page](https://www-teaching.physics.ox.ac.uk/practical_course/scripts/): SS03, Hall effect in semiconductors.
- P. Drude, *Zur Elektronentheorie der Metalle*, Annalen der Physik 306(3), 566–613 (1900), [doi:10.1002/andp.19003060312](https://doi.org/10.1002/andp.19003060312).
