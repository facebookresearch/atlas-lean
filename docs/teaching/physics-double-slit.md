# The double slit, classical and quantum

This page collects the two-slit experiment as derived statements: the classical diffraction pattern of two finite slits, the fringe contrast of partially coherent or unequal beams (both under [two-path interference](../../blueprint/roadmap/Physics/waves-and-acoustics/two-path-interference/README.md) in waves and acoustics), and the quantum two-path probability with which-path markers (under [which-path markers](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/which-path-markers/README.md) in quantum mechanics). All four pages are planned (no Lean declaration yet).

## Pages

| Page | What it states |
|---|---|
| [Fraunhofer pattern of two finite-width slits](../../blueprint/roadmap/Physics/waves-and-acoustics/two-path-interference/fraunhofer-pattern-of-two-finite-width-slits.md) | $F(\theta) = (\sin\beta/\beta)^2\cos^2(\delta/2)$, $F(0) = 1$; zeros at $a\sin\theta = n\lambda$ ($n\ne0$) and $d\sin\theta = (m+\frac12)\lambda$; missing orders; inside the central lobe the true maxima are displaced toward the centre |
| [Fringe visibility of two partially coherent beams](../../blueprint/roadmap/Physics/waves-and-acoustics/two-path-interference/fringe-visibility-of-two-partially-coherent-beams.md) | $V = 2\sqrt{I_1I_2}\,|\gamma|/(I_1+I_2)\le|\gamma|$; unequal fluxes lower $V$ even with full coherence; $\gamma = 0$ means uncentred uncorrelation, not merely zero covariance |
| [Two-path detection probability with a which-path marker](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/which-path-markers/two-path-detection-probability-with-a-which-path-marker.md) | $P(x) = |\psi_1|^2+|\psi_2|^2+2\,\mathrm{Re}(\psi_1\bar\psi_2\langle m_2,m_1\rangle)$; orthogonal markers erase the cross term even unread; eraser subsets; fair normalisation |
| [Path distinguishability and fringe visibility](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/which-path-markers/path-distinguishability-and-fringe-visibility.md) | $D^2+V^2 = 1$ for pure markers, $|w_1-w_2|\le D$; Englert's inequality for mixed markers |

## What is approximation and what is postulate

- The classical pattern is a **scalar Fraunhofer approximation**: it neglects polarization and edge fields (needs slit widths much larger than the wavelength), omits the obliquity factor, and assumes the far field $L\gg(d+a)^2/\lambda$. It is not an exact consequence of Maxwell's equations ([Maxwell's equations in a linear medium](../../blueprint/roadmap/Physics/waves-and-acoustics/rectangular-waveguides/maxwell-equations-in-a-homogeneous-linear-medium.md)).
- Treating the degree of coherence as constant across the fringes is the quasi-monochromatic approximation. With equal intensities at the slits, ideal coherent point illumination gives full contrast; unequal intensities, finite incoherent source extent or limited temporal coherence can reduce it.
- The quantum statements use the **Born rule** and **reduced states**, which are measurement postulates of quantum theory ([Born rule for POVMs](../../blueprint/roadmap/QuantumInformation/quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md), [reduced states](../../blueprint/roadmap/QuantumInformation/quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md), [Born weights](../../blueprint/roadmap/Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/finite-state/born-prob.md)).
- Experiments (Young 1804; single-electron buildup, [Tonomura et al. 1989](https://doi.org/10.1119/1.16104)) are evidence for the formulas, not proofs.

## Classical and quantum side by side

The visibility algebra is the same in both settings: the mutual coherence $\Gamma = \mathbb E[E_1\bar E_2]$ of two classical beams plays the role of the marker overlap $\langle m_2,m_1\rangle$, and the Cauchy–Schwarz inequality bounds both by the product of the norms. In the quantum case a perfect which-path record ($D = 1$) forces $V = 0$ through the [Holevo–Helstrom theorem](../../blueprint/roadmap/QuantumInformation/quantum-operations/holevohelstrom-theorem.md), and this holds whether or not the record is ever read.

## Related consequences

- Superposition of waves: [travelling-wave solutions of the wave equation](../../blueprint/roadmap/Physics/waves-and-acoustics/travelling-wave-solutions-of-the-wave-equation/wave-travelling-solves.md) and [wavelength and wavenumber](../../blueprint/roadmap/Physics/waves-and-acoustics/frequency-wavenumber-and-wavelength/wavenumber.md).
- For two identical, equally illuminated slits, the fringe factor $\cos^2(\delta/2)$ comes from adding two coherent amplitudes, and the single-slit envelope $(\sin\beta/\beta)^2$ comes from the finite width of each aperture.
- Polarization: Physlib's [harmonic plane waves and their polarization ellipse and Stokes parameters](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Electromagnetism/Vacuum/HarmonicWave.lean). Orthogonal polarizations of the two beams act as orthogonal markers and remove the fringes.
- Distinguishing states: Physlib's [state discrimination](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ProbabilisticTheory/State/Discrimination.lean) (a Helstrom bound for general probabilistic theories) and QuantumInfo's [partial traces](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/QuantumInfo/Channels/CPTP.lean).

Neither Physlib, its QuantumInfo library (at the pinned commit or at current upstream) nor the graph states a two-slit pattern, a fringe-visibility formula or a which-path complementarity relation.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, [Vol. I, chapter 30](https://www.feynmanlectures.caltech.edu/I_30.html) and [Vol. III, chapter 1](https://www.feynmanlectures.caltech.edu/III_01.html).
- T. Young, Experiments and calculations relative to physical optics (1804), [doi:10.1098/rstl.1804.0001](https://doi.org/10.1098/rstl.1804.0001).
- F. Zernike, The concept of degree of coherence (1938), [doi:10.1016/S0031-8914(38)80203-2](https://doi.org/10.1016/S0031-8914(38)80203-2).
- W. K. Wootters and W. H. Zurek, Complementarity in the double-slit experiment (1979), [doi:10.1103/PhysRevD.19.473](https://doi.org/10.1103/PhysRevD.19.473).
- M. O. Scully, B.-G. Englert and H. Walther, Quantum optical tests of complementarity (1991), [doi:10.1038/351111a0](https://doi.org/10.1038/351111a0).
- B.-G. Englert, Fringe visibility and which-way information: an inequality (1996), [doi:10.1103/PhysRevLett.77.2154](https://doi.org/10.1103/PhysRevLett.77.2154).
