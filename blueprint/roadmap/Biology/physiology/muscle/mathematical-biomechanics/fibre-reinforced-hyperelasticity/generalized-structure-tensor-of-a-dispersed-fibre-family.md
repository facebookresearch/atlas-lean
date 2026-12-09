# Generalized structure tensor of a dispersed fibre family

A family of fibres whose orientations are distributed with rotational symmetry about a mean direction $\mathbf{a}_0$ (a
unit vector) is described by an integrable orientation density $\rho(\Theta) \ge 0$. Here $\Theta \in [0, \pi]$ is the
angle from $\mathbf{a}_0$, and the density is normalized by

$$\int_0^\pi \rho(\Theta) \sin \Theta \, d\Theta = 2 .$$

The **dispersion parameter** and the **generalized structure tensor** of the family are

$$\kappa = \frac{1}{4} \int_0^\pi \rho(\Theta) \sin^3 \Theta \, d\Theta, \qquad \mathbf{H} = \kappa \mathbf{I} + (1 - 3\kappa) \, \mathbf{a}_0 \otimes \mathbf{a}_0 .$$

## Remarks

The source's claims beyond the statement above.

- "The density function $\rho(\mathbf{M})$ is defined such that $\rho(\mathbf{M}(\Theta, \Phi)) \sin \Theta \, d\Theta \, d\Phi$
  represents the (normalized) number of fibres with orientations in the range
  $[(\Theta, \Theta + d\Theta), (\Phi, \Phi + d\Phi)]$, and it has to obey the symmetry requirement
  $\rho(\mathbf{M}) \equiv \rho(-\mathbf{M})$." (Gasser, Ogden and Holzapfel 2006, Section 3.4, before equation (3.13))

## Sources

- T. C. Gasser, R. W. Ogden and G. A. Holzapfel, "Hyperelastic modelling of arterial layers with distributed collagen fibre orientations", *Journal of the Royal Society Interface* 3 (2006), 15–35, <https://doi.org/10.1098/rsif.2005.0073>:
    - Section 4.1, pp. 24–25: the rotationally symmetric density and its normalization, the dispersion parameter (4.1) and the structure tensor (4.2); the von Mises density (4.3), modified to satisfy the normalization; and the limiting cases $\kappa = 1/3$ and $\kappa = 0$ with the reduction of $\mathbf{H}$ to $\mathbf{a}_0 \otimes \mathbf{a}_0$ for $\kappa = 0$;
    - Section 4.2, p. 26: $\mathbf{H}_i : \mathbf{I} = 1$.

    For $\kappa = 1/3$ the source prints the reduction of (4.2) as $\mathbf{I}$; this page does not adopt that printed form. It also gives the normalizing constant of (4.3) through a displayed formula for the imaginary error function, which this page does not adopt.
