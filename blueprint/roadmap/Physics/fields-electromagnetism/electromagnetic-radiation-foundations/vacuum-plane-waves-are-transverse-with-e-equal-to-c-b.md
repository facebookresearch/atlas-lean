# Vacuum plane waves are transverse, with $E = cB$ and energy flux $c$ times energy density

A source-free vacuum field depending only on $s\cdot x - ct$ that vanishes far ahead has $E$ and $B$ perpendicular to $s$ and to each other, $B = s\times E/c$, equal electric and magnetic energy densities, and Poynting vector $c\,u\,s$.

Let $\epsilon_0, \mu_0 > 0$, $c = 1/\sqrt{\epsilon_0\mu_0}$, $s \in \mathbb R^3$ a unit vector, and $e, b \in C^1(\mathbb R; \mathbb R^3)$ with $e(\xi), b(\xi) \to 0$ as $\xi \to +\infty$. Suppose $E(x, t) = e(s\cdot x - ct)$ and $B(x, t) = b(s\cdot x - ct)$ satisfy the source-free vacuum Maxwell equations ($\nabla\cdot E = \nabla\cdot B = 0$, $\nabla\times E = -\partial_t B$, $\nabla\times B = \epsilon_0\mu_0\,\partial_t E$). Then for all $x, t$:

$$s\cdot E = s\cdot B = 0, \qquad B = \frac{1}{c}\, s\times E, \qquad |B| = \frac{|E|}{c}, \qquad E\cdot B = 0,$$

the energy densities agree, $\tfrac{\epsilon_0}{2}|E|^2 = \tfrac{1}{2\mu_0}|B|^2$, so $u = \epsilon_0 |E|^2$, and the Poynting vector is $S = E\times B/\mu_0 = c\,u\,s$. For the linearly polarized harmonic wave $e(\xi) = E_0\cos(k\xi + \delta)$ with $E_0 \perp s$ and $k > 0$, the time averages over a period are $\langle u\rangle = \tfrac12\epsilon_0|E_0|^2$ and $\langle S\rangle = \tfrac12 c\,\epsilon_0|E_0|^2\, s$.

Without the decay hypothesis, the conclusions hold after subtracting constant fields: $s\cdot e$ and $b - s\times e/c$ are constant, and constant uniform fields solve the equations.

## Depends on

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Proof depends on

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Expansion

This is a formalization task.

- Existing Lean: Physlib's [`ElectromagneticPotential.IsPlaneWave`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean#L75) and [`IsPlaneWave.magneticFieldMatrix_eq_propogator_cross_electricField`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/IsPlaneWave.lean#L370) give $B = s\times E/c$ up to a constant for plane waves from potentials, and [`ElectromagneticPotential.harmonicWaveX_isPlaneWave`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean#L488) gives a harmonic example.
- Acceptance: the statement is about fields; transversality is derived from the divergence equations, not assumed; the constants of integration are removed by the stated decay condition or stated explicitly; the time averages are computed over one period.

## Sources

- J. C. Maxwell, *A dynamical theory of the electromagnetic field*, Philosophical Transactions of the Royal Society of London 155 (1865), 459–512, [doi:10.1098/rstl.1865.0008](https://doi.org/10.1098/rstl.1865.0008); Part VI, “Electromagnetic theory of light”, paragraphs (91)–(100), free transcription at [Wikisource](https://en.wikisource.org/wiki/A_Dynamical_Theory_of_the_Electromagnetic_Field/Part_VI).
- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 4, “Electrodynamics”](https://www.damtp.cam.ac.uk/user/tong/em/em3.pdf), Sections 4.3.1, 4.3.2 and 4.4.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 20-1; free online edition, California Institute of Technology, [Chapter 20](https://www.feynmanlectures.caltech.edu/II_20.html).
