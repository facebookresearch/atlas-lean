# Generalized structure tensor of a dispersed fibre family

A family of fibres whose orientations are dispersed, with rotational symmetry, about a mean direction $\mathbf{a}_0$
(a unit vector) is described by an integrable orientation density $\rho(\Theta) \ge 0$. Here $\Theta \in [0, \pi]$ is the angle from
$\mathbf{a}_0$, and the density is normalized by

$$\int_0^\pi \rho(\Theta) \sin \Theta \, d\Theta = 2 .$$

The **generalized structure tensor** of the family is then

$$\mathbf{H} = \kappa \mathbf{I} + (1 - 3\kappa) \, \mathbf{a}_0 \otimes \mathbf{a}_0, \qquad \kappa = \frac{1}{4} \int_0^\pi \rho(\Theta) \sin^3 \Theta \, d\Theta,$$

so that $\mathbf{H} : \mathbf{I} = 1$. The dispersion parameter $\kappa$ measures the degree of anisotropy:

- the isotropic density $\rho \equiv 1$ gives $\kappa = \tfrac{1}{3}$ and $\mathbf{H} = \tfrac{1}{3} \mathbf{I}$. The converse fails, since
  $\kappa$ is a single moment and does not determine $\rho$;
- perfect alignment along $\mathbf{a}_0$ is not given by any density. It is the singular limit of densities concentrating
  at $\Theta = 0$ and $\pi$, in which $\kappa \to 0$ and $\mathbf{H} \to \mathbf{a}_0 \otimes \mathbf{a}_0$.

A standard example is the transversely isotropic, $\pi$-periodic von Mises density with concentration $b > 0$,

$$\rho(\Theta) = 4 \sqrt{\frac{b}{2\pi}} \, \frac{\exp\bigl[ b (\cos(2\Theta) + 1) \bigr]}{\operatorname{erfi}(\sqrt{2b})},$$

where $\operatorname{erfi}$ is the imaginary error function. For every $b > 0$ its dispersion parameter satisfies
$0 < \kappa < \tfrac{1}{3}$; it tends to $0$ as $b \to \infty$ and to $\tfrac{1}{3}$ as $b \to 0$, so the endpoints are only limits.

## Depends on

## Proof depends on

## Sources

- T. C. Gasser, R. W. Ogden and G. A. Holzapfel, "Hyperelastic modelling of arterial layers with distributed collagen fibre orientations", *Journal of the Royal Society Interface* 3 (2006), 15–35, <https://doi.org/10.1098/rsif.2005.0073>. Read in the published article PDF in the authors' institutional repository, rendered as page images (journal pages 24–26): Section 4.1, equations (4.1)–(4.3), the limits of $\kappa$ and the extreme distributions, and the remark $\mathbf{H}_i : \mathbf{I} = 1$ in Section 4.2.

    The normalization is the specialization of (3.13) stated in Section 4.1. The source states the one-to-one relation between $\kappa$ and $b$ from a numerical computation (its Figure 3); this page does not state it. The strict bounds $0 < \kappa < \tfrac{1}{3}$ for $b > 0$ are derived here. The density is positive and not a point mass, so $\kappa > 0$. It is a strictly increasing function of $\cos^2\Theta$, so its mean of $\cos^2\Theta$ exceeds the uniform value $\tfrac{1}{3}$, which gives $\kappa < \tfrac{1}{3}$. The source's displayed formula for $\operatorname{erfi}$ omits the factor $i$ in the argument of $\operatorname{erf}$. This page names the function, as the source also does in words and by citation, without restating that formula.
