# Transversality, field magnitudes and energy flux of a vacuum plane wave

A source-free vacuum field depending only on $s\cdot x - ct$ that vanishes far ahead has $E$ and $B$ perpendicular to $s$ and to each other, $B = s\times E/c$, equal electric and magnetic energy densities, and Poynting vector $c\,u\,s$; a harmonic wave with $B = s\times E/c$ carries the mean flux $\tfrac12 c\epsilon_0|E_0|^2$.

Let $\epsilon_0, \mu_0 > 0$, $c = 1/\sqrt{\epsilon_0\mu_0}$ and $s \in \mathbb R^3$ a unit vector. For fields $E, B$ write the energy density and the Poynting vector

$$u = \frac{\epsilon_0}{2}|E|^2 + \frac{1}{2\mu_0}|B|^2, \qquad S = \frac{1}{\mu_0}\, E\times B .$$

1. (Decaying profiles.) Let $e, b \in C^1(\mathbb R; \mathbb R^3)$ with $e(\xi), b(\xi) \to 0$ as $\xi \to +\infty$, and suppose $E(x, t) = e(s\cdot x - ct)$ and $B(x, t) = b(s\cdot x - ct)$ satisfy the source-free vacuum Maxwell equations ($\nabla\cdot E = \nabla\cdot B = 0$, $\nabla\times E = -\partial_t B$, $\nabla\times B = \epsilon_0\mu_0\,\partial_t E$). Then for all $x, t$

    $$s\cdot E = s\cdot B = 0, \qquad B = \frac{1}{c}\, s\times E, \qquad |B| = \frac{|E|}{c}, \qquad E\cdot B = 0,$$

    the electric and magnetic energy densities agree, so $u = \epsilon_0 |E|^2$, and $S = c\,u\,s$.

2. (Without decay.) For profiles as in part 1 without the decay condition, $a=s\cdot e$ is a constant scalar and $B_c=b-s\times e/c$ is a constant vector. Removing the uniform fields $a\,s$ and $B_c$ leaves transverse fields $E-a\,s$ and $B-B_c$ satisfying the identities in part 1. More generally, adding uniform fields $E_c,B_c$ to the zero-mean harmonic wave of part 3 increases its mean energy density by $\tfrac{\epsilon_0}{2}|E_c|^2+\tfrac{1}{2\mu_0}|B_c|^2$.

3. (Harmonic waves.) Let $k > 0$, $\delta \in \mathbb R$ and $E_0 \in \mathbb R^3$ with $E_0 \perp s$, and put

    $$E = E_0\cos\big(k(s\cdot x - ct) + \delta\big), \qquad B = \frac{1}{c}\, s\times E .$$

    These fields solve the source-free vacuum Maxwell equations, satisfy the identities of part 1, and are periodic in $t$ with period $T = 2\pi/(kc)$. At every $x$, the averages over any interval of length $T$ are

    $$\langle u\rangle = \tfrac12\epsilon_0|E_0|^2, \qquad \langle S\rangle = \tfrac12 c\,\epsilon_0|E_0|^2\, s .$$

    For $E_0=0$ both fields vanish. At $k=0$ the fields are constant; there is no oscillation frequency or distinguished period, and the factor $1/2$ from averaging a varying cosine squared does not apply.

## Depends on

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Proof depends on

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)

## Expansion

Write $\xi = s\cdot x - ct$. The divergence equations give $s\cdot e' = s\cdot b' = 0$ and Faraday's law gives $s\times e' = c\, b'$; integrating gives part 2, and the decay condition sets the constants to zero, which gives part 1. The identities are vector algebra with $|s| = 1$ and $\epsilon_0\mu_0 c^2 = 1$. For part 3, substitute into the four equations, using $s\times(s\times E_0) = -E_0$; then $u = \epsilon_0|E_0|^2\cos^2(\cdot)$, and the mean of $\cos^2$ over a period is $\tfrac12$. Transversality is derived from the divergence equations, not assumed.

## Sources

- J. C. Maxwell, *A dynamical theory of the electromagnetic field*, Philosophical Transactions of the Royal Society of London 155 (1865), 459–512, [doi:10.1098/rstl.1865.0008](https://doi.org/10.1098/rstl.1865.0008); Part VI, “Electromagnetic theory of light”, paragraphs (91)–(100), free transcription at [Wikisource](https://en.wikisource.org/wiki/A_Dynamical_Theory_of_the_Electromagnetic_Field/Part_VI).
- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 4, “Electrodynamics”](https://www.damtp.cam.ac.uk/user/tong/em/em3.pdf), Sections 4.3.1, 4.3.2 and 4.4.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 20-1; free online edition, California Institute of Technology, [Chapter 20](https://www.feynmanlectures.caltech.edu/II_20.html).
