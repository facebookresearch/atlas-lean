# Source-free fields in a homogeneous medium obey the wave or telegraph equation

Every component of a source-free electromagnetic field in a homogeneous linear medium satisfies $\nabla^2 u = \epsilon\mu\,\partial_t^2 u + \sigma\mu\,\partial_t u$; in a lossless medium this is the wave equation with speed $1/\sqrt{\epsilon\mu}$, which in vacuum is $1/\sqrt{\epsilon_0\mu_0}$.

Let $\Omega \subseteq \mathbb R^3$ and $J \subseteq \mathbb R$ be open, $\epsilon, \mu > 0$, $\sigma \ge 0$, and let $E, H \in C^2(\Omega\times J; \mathbb R^3)$ solve the source-free Maxwell equations of the medium, that is $\nabla\cdot E = \nabla\cdot H = 0$, $\nabla\times E = -\mu\,\partial_t H$ and $\nabla\times H = \sigma E + \epsilon\,\partial_t E$. Then each Cartesian component $u$ of $E$ and of $H$ satisfies

$$\nabla^2 u = \epsilon\mu\,\frac{\partial^2 u}{\partial t^2} + \sigma\mu\,\frac{\partial u}{\partial t} .$$

For $\sigma = 0$ this is the wave equation with speed $v = 1/\sqrt{\epsilon\mu}$; for the vacuum, $\epsilon = \epsilon_0$, $\mu = \mu_0$, $\sigma = 0$, the speed is $c = 1/\sqrt{\epsilon_0\mu_0}$, and for a medium of refractive index $n = \sqrt{\epsilon\mu/(\epsilon_0\mu_0)}$ it is $c/n$.

The divergence equations are needed: without them, $\nabla\times\nabla\times E = -\nabla^2 E$ fails. The statement concerns the equations; that light is such a wave, at the measured speed of light, is a physical identification, made by Maxwell from the agreement of $1/\sqrt{\epsilon_0\mu_0}$, measured electrically, with measured speeds of light.

## Depends on

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Proof depends on

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Expansion

Take the curl of Faraday's law and use $\nabla\times\nabla\times F = \nabla(\nabla\cdot F) - \nabla^2 F$, the divergence equation, the commutation of $\partial_t$ with the curl for $C^2$ fields, and the Ampère–Maxwell law; then $-\nabla^2 E = -\mu\sigma\,\partial_t E - \mu\epsilon\,\partial_t^2 E$, and likewise for $H$. The fields are the data, with no potential, and the lossy case $\sigma > 0$ is included.

## Sources

- J. C. Maxwell, *A dynamical theory of the electromagnetic field*, Philosophical Transactions of the Royal Society of London 155 (1865), 459–512, [doi:10.1098/rstl.1865.0008](https://doi.org/10.1098/rstl.1865.0008); Part VI, “Electromagnetic theory of light”, paragraphs (91)–(100), free transcription at [Wikisource](https://en.wikisource.org/wiki/A_Dynamical_Theory_of_the_Electromagnetic_Field/Part_VI).
- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 4, “Electrodynamics”](https://www.damtp.cam.ac.uk/user/tong/em/em3.pdf), Section 4.3, “And there was light”.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 20-1; free online edition, California Institute of Technology, [Chapter 20](https://www.feynmanlectures.caltech.edu/II_20.html).
