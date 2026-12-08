# Benjamin–Feir modulational instability threshold for finite-depth Stokes waves

The finite-depth Benjamin–Feir nonlinear modulation coefficient $\mathcal{M}(kh)$ changes sign at a unique critical dimensionless depth $k_c h \approx 1.36278$, separating shallow-to-intermediate defocusing waves ($kh < k_c h$) from deep-water focusing modulationally unstable waves ($kh > k_c h$).

**Theorem (Benjamin–Feir; Hasimoto–Ono; Whitham).** Let $g > 0$, $k > 0$, and $h > 0$, and set $q := kh > 0$, $s := \tanh(q) \in (0, 1)$, dimensionless dispersion $\tilde{\omega}(q) := \sqrt{q s}$, dimensionless phase speed $\tilde{c}_p := \sqrt{s/q}$, dimensionless group speed $\tilde{c}_g := \tilde{\omega}'(q) = \frac{1}{2}\tilde{c}_p\bigl(1 + \frac{2q}{\sinh(2q)}\bigr) \in (0, 1)$, and dimensionless dispersion curvature $\kappa(q) := q^2 \tilde{\omega}''(q) / \tilde{\omega}(q) < 0$. Define the finite-depth Benjamin–Feir nonlinear coefficient

$$
\mathcal{M}(q) := 9 - 10 s^2 + 9 s^4 - \frac{2 s^2}{1 - \tilde{c}_g^2} \left( 4 \tilde{c}_p^2 + 4 \tilde{c}_p \tilde{c}_g (1 - s^2) + (1 - s^2)^2 \right).
$$

Then:

1. **Unique critical-depth root:** $\mathcal{M}(q)$ has a unique positive root $q_c = k_c h \in (1.3627, 1.3628)$ (approximately $1.3627827567$), with $\mathcal{M}(q) < 0$ for $0 < q < q_c$ and $\mathcal{M}(q) > 0$ for $q > q_c$, and $\lim_{q \to +\infty} \mathcal{M}(q) = 8 > 0$.
2. **Envelope sideband instability band:** In the finite-depth cubic NLS envelope equation $\mathrm{i} A_T + \frac{1}{2}\omega''(k) A_{XX} - \frac{\omega k^2 \mathcal{M}(q)}{16 s^4} |A|^2 A = 0$ (Hasimoto and Ono 1972, whose deep-water limit is the focusing cubic NLS equation), a uniform Stokes wavetrain of steepness $\varepsilon = ka > 0$ is linearly unstable to sideband perturbations of wavenumber shift $\delta k$ precisely when $q > q_c$ and

$$
0 < \left|\frac{\delta k}{k}\right| < \varepsilon \sqrt{\frac{\mathcal{M}(q)}{-4 s^4 \kappa(q)}},
$$

which in the deep-water limit $q \to +\infty$ ($\kappa(q) \to -1/4$, $s \to 1$, $\mathcal{M}(q) \to 8$) gives the Benjamin–Feir band $0 < |\delta k / k| < 2\sqrt{2}\,\varepsilon$ with maximum growth rate $\frac{1}{2}\omega_0 \varepsilon^2$ at $|\delta k / k| = 2\varepsilon$.

## Depends on

- [Levi-Civita existence and Stokes expansion of small-amplitude periodic waves](levi-civita-small-amplitude-stokes-wave-existence.md)
- [Deep-water focusing cubic nonlinear Schrödinger wave-packet envelope](deep-water-focusing-cubic-nls-envelope-equation.md)
- [Group velocity of a narrow-band wave packet](../../waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Proof depends on

- [Levi-Civita existence and Stokes expansion of small-amplitude periodic waves](levi-civita-small-amplitude-stokes-wave-existence.md)
- [Deep-water focusing cubic nonlinear Schrödinger wave-packet envelope](deep-water-focusing-cubic-nls-envelope-equation.md)
- [Group velocity of a narrow-band wave packet](../../waves-and-acoustics/superposition-beats-and-group-velocity/group-velocity-of-a-wave-packet.md)

## Sources

- T. B. Benjamin and J. E. Feir, *The disintegration of wave trains on deep water. Part 1. Theory*, J. Fluid Mech. 27(3) (1967), 417–430, [DOI:10.1017/s002211206700045x](https://doi.org/10.1017/s002211206700045x).
- H. Hasimoto and H. Ono, *Nonlinear modulation of gravity waves*, J. Phys. Soc. Jpn. 33(3) (1972), 805–811, [DOI:10.1143/jpsj.33.805](https://doi.org/10.1143/jpsj.33.805).
- G. B. Whitham, *Linear and Nonlinear Waves*, Wiley-Interscience (1974; repr. 1999), Chapter 16, [DOI:10.1002/9781118032954](https://doi.org/10.1002/9781118032954).
