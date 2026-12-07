# Intensity reflectance at an acoustic tissue interface

Echo strength at an ideal interface is governed by acoustic impedance mismatch. The intensity reflectance compares reflected intensity with incident intensity **at the interface**, not with the intensity of the echo that eventually reaches the receiver.

Model the two sides as homogeneous, lossless fluids with positive densities $\rho_1,\rho_2$ and sound speeds $c_1,c_2>0$. Write $Z_i=\rho_i c_i$ for their characteristic acoustic impedances.

**Definition.** For a plane wave of positive incident intensity at normal incidence on a flat interface, the model's intensity reflectance is

$$
R=\frac{I_{\mathrm{reflected}}}{I_{\mathrm{incident}}}=\left(\frac{Z_2-Z_1}{Z_2+Z_1}\right)^2.
$$

Here $Z_1+Z_2>0$. The square distinguishes an intensity ratio from a signed pressure-amplitude ratio. An impedance match gives $R=0$, even when the densities differ. With the textbook's rounded fat and muscle impedances of 1.34 and 1.70 in units of $10^6\,\mathrm{kg}/(\mathrm{m}^2\,\mathrm{s})$, $R\approx0.014$: about 1.4% of the incident intensity is reflected. This is not an estimate of the scanner's displayed brightness; return-path attenuation is outside this interface model.

## Depends on

None; both media and their impedances are specified above.

## Proof depends on

None; the page specifies the interface model rather than deriving its boundary conditions.

## Sources

- P. P. Urone and R. Hinrichs, [College Physics 2e, §17.7, Ultrasound](https://openstax.org/books/college-physics-2e/pages/17-7-ultrasound), “Ultrasound in Medical Diagnostics,” Table 17.5 and the fat–muscle reflection example.
