# Generalized structure tensor of a dispersed fibre family

A family of fibres whose orientations are distributed with rotational symmetry about a mean direction $\mathbf{a}_0$ (a
unit vector) is described by an integrable orientation density $\rho(\Theta) \ge 0$. Here $\Theta \in [0, \pi]$ is the
angle from $\mathbf{a}_0$, and the density is normalized by

$$\int_0^\pi \rho(\Theta) \sin \Theta \, d\Theta = 2 .$$

The **dispersion parameter** and the **generalized structure tensor** of the family are

$$\kappa = \frac{1}{4} \int_0^\pi \rho(\Theta) \sin^3 \Theta \, d\Theta, \qquad \mathbf{H} = \kappa \mathbf{I} + (1 - 3\kappa) \, \mathbf{a}_0 \otimes \mathbf{a}_0 .$$

## Remarks

These remarks are background from the source; they are not part of the definition.

- $\mathbf{H} : \mathbf{I} = 1$.

- The parameter $\kappa$ describes the fibre distribution in an integral sense, its degree of anisotropy. The isotropic
    distribution, $\rho \equiv 1$, has $\kappa = \tfrac{1}{3}$. In the ideal-alignment limit along $\mathbf{a}_0$, described by the
    source with a Dirac distribution rather than an integrable density, $\kappa = 0$ and $\mathbf{H} = \mathbf{a}_0 \otimes \mathbf{a}_0$.

- A standard example is the transversely isotropic, $\pi$-periodic von Mises distribution with concentration parameter
    $b > 0$, normalized as above:

    $$\rho(\Theta) \propto \exp\bigl[ b \bigl( \cos(2\Theta) + 1 \bigr) \bigr] .$$

    As $b \to 0$, $\rho \to 1$, so the isotropic case is the limit $b \to 0$; ideal alignment is the limit $b \to \infty$. For
    this family the dispersion parameter lies in $[0, \tfrac{1}{3}]$.

## Depends on

## Proof depends on

## Sources

- T. C. Gasser, R. W. Ogden and G. A. Holzapfel, "Hyperelastic modelling of arterial layers with distributed collagen fibre orientations", *Journal of the Royal Society Interface* 3 (2006), 15–35, <https://doi.org/10.1098/rsif.2005.0073>:
    - Section 4.1, pp. 24–25: the rotationally symmetric density and its normalization, the dispersion parameter (4.1) and the structure tensor (4.2); the von Mises density (4.3), modified to satisfy the normalization; and the limiting cases $\kappa = 1/3$ and $\kappa = 0$ with the reduction of $\mathbf{H}$ to $\mathbf{a}_0 \otimes \mathbf{a}_0$ for $\kappa = 0$;
    - Section 4.2, p. 26: $\mathbf{H}_i : \mathbf{I} = 1$.

    For $\kappa = 1/3$ the source prints the reduction of (4.2) as $\mathbf{I}$; this page does not adopt that printed form. It also gives the normalizing constant of (4.3) through a displayed formula for the imaginary error function, which this page does not adopt.
