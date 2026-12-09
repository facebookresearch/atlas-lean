# Equivalent current dipole and infinite-homogeneous-medium fields

An equivalent current dipole idealizes a localized cortical patch as a point source $(r_0, q)$ whose infinite-medium electric potential and Biot–Savart magnetic field provide the driving terms for spherical and BEM head models.

**Definition.** An **equivalent current dipole** inside a conductor $\Omega \subset \mathbb{R}^3$ is a pair $(r_0, q) \in \Omega \times \mathbb{R}^3$ specifying a position $r_0$ and dipole moment vector $q$ (formally representing the distributional primary current $J^p(r) = q\,\delta(r - r_0)$). In an unbounded homogeneous medium of constant conductivity $\sigma_0 > 0$ and permeability $\mu_0 > 0$, the **infinite-medium electric potential** $V_\infty$ and **infinite-medium magnetic field** $B_\infty$ at every observation point $r \ne r_0$ are

$$
V_\infty(r) = \frac{1}{4\pi\sigma_0}\,\frac{q \cdot (r - r_0)}{\|r - r_0\|_2^3}, \qquad B_\infty(r) = \frac{\mu_0}{4\pi}\,\frac{q \times (r - r_0)}{\|r - r_0\|_2^3}.
$$

Both $V_\infty(r)$ and $B_\infty(r)$ are linear functions of the dipole moment $q \in \mathbb{R}^3$ for fixed $(r, r_0)$ with $r \ne r_0$.

## Depends on

- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md)

## Proof depends on

- [Quasistatic Maxwell volume-conductor model for EEG and MEG](quasistatic-maxwell-volume-conductor-model.md)

## Sources

- J. Sarvas, "Basic mathematical and electromagnetic concepts of the biomagnetic inverse problem", *Physics in Medicine and Biology* 32(1) (1987), 11–22, Section 2, Equations (11)–(12), [doi:10.1088/0031-9155/32/1/004](https://doi.org/10.1088/0031-9155/32/1/004).
- M. Hämäläinen et al., "Magnetoencephalography — theory, instrumentation, and applications", *Reviews of Modern Physics* 65(2) (1993), 413–497, Section IV.B, [doi:10.1103/RevModPhys.65.413](https://doi.org/10.1103/RevModPhys.65.413).
