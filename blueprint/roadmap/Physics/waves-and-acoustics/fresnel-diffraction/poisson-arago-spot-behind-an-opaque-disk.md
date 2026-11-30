# The Poisson–Arago spot behind an opaque disk

In the scalar Fresnel model with coherent plane-wave illumination, the on-axis intensity behind an opaque disk equals the unobstructed intensity. For a Gaussian incident beam the intensity ratio is instead $e^{-2\varepsilon a^2}$ and approaches one in the plane-wave limit.

**Theorem.** Let $k>0$, $a>0$, and let $A_a=\{\xi\in\mathbb R^2:|\xi|>a\}$ be the transmitting part of a screen that is opaque on the closed disk of radius $a$. With the [Fresnel diffraction fields](fresnel-diffraction-field-of-a-planar-screen.md) $U^\varepsilon_A$ and $U_A$, for every $\varepsilon>0$ and $z>0$

$$
U^\varepsilon_{A_a}(0,z)=U^\varepsilon_{\mathbb R^2}(0,z)\,e^{-\varepsilon a^2}\,e^{ika^2/(2z)},\qquad\text{so}\qquad \frac{|U^\varepsilon_{A_a}(0,z)|^2}{|U^\varepsilon_{\mathbb R^2}(0,z)|^2}=e^{-2\varepsilon a^2}.
$$

The plane-wave field on the axis exists for every $z>0$ and equals

$$
U_{A_a}(0,z)=e^{ikz}\,e^{ika^2/(2z)},\qquad |U_{A_a}(0,z)|^2=1=|U_{\mathbb R^2}(0,z)|^2 .
$$

Thus in the plane-wave limit the on-axis spot is as bright as the unobstructed beam. With time dependence $e^{-i\omega t}$ the factor $e^{+ika^2/(2z)}$ corresponds to the extra paraxial path length $a^2/(2z)$ from the rim: the oscillation lags the unobstructed wave by $ka^2/(2z)$ in phase (modulo $2\pi$). For a Gaussian beam the intensity ratio is instead $e^{-2\varepsilon a^2}$, the incident intensity at the rim relative to its center.

The theorem concerns the axis only and a single wavelength with a perfectly coherent, collimated beam. It makes no claim about the field off the axis or about the width of the spot, and none for a source of finite angular size, for partially coherent or polychromatic light, or for a disk whose edge is not exactly circular. An extended source lowers the relative intensity of the spot, as Reisinger, Leufke, Gleiter and Hahn analyse; since the on-axis result above holds for every wavenumber $k$, the model's spot on the axis is the same for each wavelength, so in this model polychromatic light changes it only off the axis. The model itself also neglects polarization, the edge conditions beyond Kirchhoff's and the error of the paraxial approximation, which grows as the disk subtends larger angles.

## Depends on

- [Fresnel diffraction field of a planar screen](fresnel-diffraction-field-of-a-planar-screen.md)

## Proof depends on

- [Babinet complementarity and the on-axis field of a circular aperture](babinet-complementarity-and-the-circular-aperture.md)
- [Fresnel diffraction field of a planar screen](fresnel-diffraction-field-of-a-planar-screen.md)

## Expansion

Since the circle $|\xi|=a$ has measure zero, $A_a$ and the open disk $D_a$ are complementary up to a null set, and complementarity gives $U^\varepsilon_{A_a}=U^\varepsilon_{\mathbb R^2}-U^\varepsilon_{D_a}$. On the axis, the formulas for the unobstructed beam and the circular aperture give

$$
U^\varepsilon_{A_a}(0,z)=\frac{e^{ikz}}{1+2i\varepsilon z/k}\,e^{-\varepsilon a^2}e^{ika^2/(2z)},
$$

which is the first claim; letting $\varepsilon\to0^+$ gives the second.

Historically, Poisson, a member of the 1818–1819 prize commission of the Paris Academy, deduced this consequence of Fresnel's wave theory as an objection, and Arago's experiment for the commission observed the spot, which became evidence for the wave theory.

## Sources

- F. Arago, "Rapport fait par M. Arago à l'Académie des Sciences, au nom de la Commission qui avait été chargée d'examiner les Mémoires envoyés au concours pour le prix de la diffraction", *Annales de Chimie et de Physique* (2nd series) 11, pp. 5–30, 1819, [HathiTrust](https://babel.hathitrust.org/cgi/pt?id=iau.31858046217711;view=1up;seq=11) (the commission's report recording the prediction and the observation; not read here, cited for the history).
- J. E. Harvey and J. L. Forgham, "The spot of Arago: New relevance for an old phenomenon", *American Journal of Physics* 52(3), pp. 243–247, 1984, doi:[10.1119/1.13681](https://doi.org/10.1119/1.13681).
- T. Reisinger, P. M. Leufke, H. Gleiter and H. Hahn, "On the relative intensity of Poisson's spot", *New Journal of Physics* 19, 033022, 2017, doi:[10.1088/1367-2630/aa5e7f](https://doi.org/10.1088/1367-2630/aa5e7f) (the reduction of the spot's intensity for an extended source).
- M. Born and E. Wolf, *Principles of Optics*, 7th (expanded) edition, Cambridge University Press, 1999, ISBN 0-521-64222-1, Chapter 8.
