# In vacuum every frequency travels at $c$: $\omega = c|k|$ and $\lambda\nu = c$

A harmonic plane wave $E_0\cos(k\cdot x - \omega t + \delta)$ with matching magnetic field solves the source-free vacuum Maxwell equations exactly when $E_0 \perp k$ and $\omega^2 = c^2|k|^2$, whatever the frequency, so radio waves and light differ only in frequency.

Let $\epsilon_0, \mu_0 > 0$, $c = 1/\sqrt{\epsilon_0\mu_0}$, $k \in \mathbb R^3 \setminus \{0\}$, $\omega > 0$, $\delta \in \mathbb R$ and $E_0 \in \mathbb R^3 \setminus \{0\}$. Then there is $B_0 \in \mathbb R^3$ such that

$$E = E_0\cos(k\cdot x - \omega t + \delta), \qquad B = B_0\cos(k\cdot x - \omega t + \delta)$$

solve the source-free vacuum Maxwell equations if and only if $k\cdot E_0 = 0$ and $\omega = c|k|$; then $B_0 = k\times E_0/\omega$. Consequently the phase velocity $\omega/|k|$ equals $c$ for every $\omega$, the vacuum is nondispersive, and the wavelength $\lambda = 2\pi/|k|$ and frequency $\nu = \omega/(2\pi)$ satisfy $\lambda\nu = c$.

The names radio, microwave, infrared, visible light and so on are conventional bands of $\nu$, not distinctions the equations make; any physical difference between them enters through material response, antennas and detectors.

## Depends on

None.

## Proof depends on

- [Source-free fields in a homogeneous medium obey the wave or telegraph equation](wave-and-telegraph-equations-in-a-homogeneous-medium.md)

## Expansion

This is a formalization task.

- Existing Lean: Physlib's [`ElectromagneticPotential.harmonicWaveX`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean#L78) and [`harmonicWaveX_isExtrema`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean#L446) give the existence direction along the $x$-axis. The conversions $\omega = 2\pi\nu$ and $\lambda = 2\pi/k$ are the Lean-linked pages under [frequency, wavenumber and wavelength](../../waves-and-acoustics/frequency-wavenumber-and-wavelength/README.md).
- Acceptance: both directions, for an arbitrary direction $k$; necessity of $\omega = c|k|$ from the wave equation, and of $k\cdot E_0 = 0$ from Gauss's law; the band names stay in prose.

## Sources

- D. Tong, *Lectures on Electromagnetism*, University of Cambridge, [Section 4, “Electrodynamics”](https://www.damtp.cam.ac.uk/user/tong/em/em3.pdf), Section 4.3.1, “Solving the wave equation”.
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 20-1; free online edition, California Institute of Technology, [Chapter 20](https://www.feynmanlectures.caltech.edu/II_20.html).
