# In vacuum every frequency travels at $c$: $\omega = c|k|$ and $\lambda\nu = c$

A harmonic plane wave $E_0\cos(k\cdot x - \omega t + \delta)$ with matching magnetic field solves the source-free vacuum Maxwell equations exactly when $E_0 \perp k$ and $\omega^2 = c^2|k|^2$, whatever the frequency, so radio waves and light differ only in frequency.

Let $\epsilon_0, \mu_0 > 0$, $c = 1/\sqrt{\epsilon_0\mu_0}$, $k \in \mathbb R^3 \setminus \{0\}$, $\omega > 0$, $\delta \in \mathbb R$ and $E_0 \in \mathbb R^3 \setminus \{0\}$. Then there is $B_0 \in \mathbb R^3$ such that

$$E = E_0\cos(k\cdot x - \omega t + \delta), \qquad B = B_0\cos(k\cdot x - \omega t + \delta)$$

solve the source-free vacuum Maxwell equations if and only if $k\cdot E_0 = 0$ and $\omega = c|k|$; then $B_0 = k\times E_0/\omega$. Consequently the phase velocity $\omega/|k|$ equals $c$ for every $\omega$, the vacuum is nondispersive, and the wavelength $\lambda = 2\pi/|k|$ and frequency $\nu = \omega/(2\pi)$ satisfy $\lambda\nu = c$.

The names radio, microwave, infrared, visible light and so on are conventional bands of $\nu$, not distinctions the equations make; any physical difference between them enters through material response, antennas and detectors.

## Depends on

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)
- [Wavelength λ = 2π/k of a wavenumber k](../../waves-and-acoustics/frequency-wavenumber-and-wavelength/wavelength.md)
- [Frequency ν = ω/(2π) of an angular frequency ω](../../waves-and-acoustics/frequency-wavenumber-and-wavelength/frequency.md)

## Proof depends on

- [Maxwell's equations in a homogeneous linear medium](../../waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)
- [Source-free fields in a homogeneous medium obey the wave or telegraph equation](wave-and-telegraph-equations-in-a-homogeneous-medium.md)

## Expansion

Each Cartesian component of $E$ solves the wave equation with speed $c$, which for $\cos(k\cdot x - \omega t + \delta)$ forces $\omega^2 = c^2|k|^2$; Gauss's law forces $k\cdot E_0 = 0$; Faraday's law gives $\omega B_0 = k\times E_0$; and the Ampère–Maxwell law then holds by $k\times(k\times E_0) = -|k|^2 E_0$. Conversely these conditions give a solution, in every direction $k$. The conversions $\omega = 2\pi\nu$ and $\lambda = 2\pi/k$ are those of [frequency, wavenumber and wavelength](../../waves-and-acoustics/frequency-wavenumber-and-wavelength/README.md).

## Sources

- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 4, “Electrodynamics”](https://www.damtp.cam.ac.uk/user/tong/em/em3.pdf), Section 4.3.1, “Solving the wave equation”.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 20-1; free online edition, California Institute of Technology, [Chapter 20](https://www.feynmanlectures.caltech.edu/II_20.html).
