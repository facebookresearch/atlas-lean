# MRI k-space signal equation

Under linear magnetic field gradients with negligible relaxation during readout, the demodulated MRI receiver signal samples the two-dimensional spatial Fourier transform of the transverse spin density along a gradient-driven k-space trajectory.

**Definition.** Let $\rho \in L^1(\mathbb{R}^2; \mathbb{C})$ denote the effective excited transverse spin density in a two-dimensional slice, let $\gamma \ne 0$ be the gyromagnetic ratio, and let $\mathbf{G} : [0, T] \to \mathbb{R}^2$ be an integrable linear spatial-encoding magnetic field gradient waveform producing local off-resonance field $\Delta B(\mathbf{r}, t) = \mathbf{G}(t) \cdot \mathbf{r}$ in the rotating frame of the [rotating-frame Bloch equations](rotating-frame-bloch-equations.md). Define the **k-space trajectory** $\mathbf{k} : [0, T] \to \mathbb{R}^2$ by

$$\mathbf{k}(t) = \frac{\gamma}{2\pi} \int_0^t \mathbf{G}(\tau)\,d\tau.$$

Neglecting $T_2$ decay, off-resonance inhomogeneity, and receiver coil-sensitivity variation over $[0, T]$, the idealized **MRI k-space signal equation** is

$$s(t) = \int_{\mathbb{R}^2} \rho(\mathbf{r})\,e^{-2\pi i\,\mathbf{k}(t) \cdot \mathbf{r}}\,d\mathbf{r} = \hat{\rho}\bigl(\mathbf{k}(t)\bigr),$$

where $\hat{\rho}$ is the [two-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier2.md) of $\rho$.

## Depends on

- [Rotating-frame Bloch equations and free-precession relaxation](rotating-frame-bloch-equations.md)
- [Two-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier2.md)

## Proof depends on

None.

## Sources

- D. B. Twieg, "The k-trajectory formulation of the NMR imaging process with applications in analysis and synthesis of imaging methods", *Medical Physics* 10(5) (1983), 610–621, <https://doi.org/10.1118/1.595331>.
- S. Ljunggren, "A simple graphical representation of Fourier-based imaging methods", *Journal of Magnetic Resonance* 54(2) (1983), 338–343, <https://doi.org/10.1016/0022-2364(83)90060-4>.
- Z.-P. Liang and P. C. Lauterbur, *Principles of Magnetic Resonance Imaging: A Signal Processing Perspective*, IEEE Press / Wiley (2000), Chapter 5 (k-space formulation of MRI signal), <https://doi.org/10.1109/9780470545652>.
