# Vertical eddy-diffusion chemical scale height and Damköhler number

The steady eddy-diffusion equation with first-order loss, $K_z\,d(n_a\,dC/dz)/dz = k\,n_a C$, in an isothermal atmosphere of scale height $H$ has exactly one solution with $C(0) = C_0$ that stays bounded aloft, $C(z) = C_0 e^{-z/H_c}$ with $H_c = 2H/(\sqrt{1 + 4\,\mathrm{Da}} - 1)$ and Damköhler number $\mathrm{Da} = kH^2/K_z$.

**Setting.** Let $z \ge 0$ be height, $n_a(z) = n_0 e^{-z/H}$ the air number density of an isothermal hydrostatic atmosphere with $n_0 > 0$ and scale height $H > 0$, and $C(z)$ the mixing ratio of a trace gas emitted at the surface, continuous on $[0, \infty)$ and twice differentiable on $z > 0$. Assume horizontal homogeneity, steady state, a constant vertical eddy diffusivity $K_z > 0$, a constant first-order chemical loss frequency $k > 0$, and no chemical source aloft. The upward eddy flux of the gas is $\Phi(z) = -K_z n_a\, dC/dz$ for $z > 0$, with surface value defined as the right limit $\Phi(0) = \lim_{z \to 0^{+}} \Phi(z)$, and the budget is

$$
K_z \frac{d}{dz}\left(n_a \frac{dC}{dz}\right) - k\, n_a C = 0, \qquad z > 0, \qquad C(0) = C_0 > 0.
$$

**Theorem.** Let $\mathrm{Da} = kH^2/K_z > 0$. Among solutions with $C(0) = C_0$, exactly one stays bounded as $z \to \infty$, namely

$$
C(z) = C_0\, e^{-z/H_c}, \qquad H_c = \frac{2H}{\sqrt{1 + 4\,\mathrm{Da}} - 1} > 0.
$$

The ratio $H_c/H$ depends only on $\mathrm{Da}$ and is strictly decreasing in it, with $(H_c/H)\,\mathrm{Da} \to 1$ as $\mathrm{Da} \to 0$ and $H_c/\sqrt{K_z/k} \to 1$ as $\mathrm{Da} \to \infty$. The surface emission flux balances the column loss:

$$
\Phi(0) = \frac{K_z n_0 C_0}{H_c} = k \int_0^\infty n_a C\, dz.
$$

*Proof.* Dividing by $K_z n_a > 0$ and using $n_a'/n_a = -1/H$ gives $C'' - C'/H - (k/K_z)C = 0$. The roots of $r^2 - r/H - k/K_z = 0$ are $r_\pm = (1 \pm \sqrt{1 + 4\,\mathrm{Da}})/(2H)$, with $r_+ > 1/H > 0 > r_-$, and the operator factors as $(D - r_+)(D - r_-)$ with $D = d/dz$. Set $w = C' - r_-C$; the equation says $w' = r_+w$, so $(we^{-r_+z})' = 0$ and $w = w_0e^{r_+z}$. Then $(Ce^{-r_-z})' = w_0e^{(r_+ - r_-)z}$, which integrates to $C = be^{r_-z} + \frac{w_0}{r_+ - r_-}e^{r_+z}$. Boundedness forces $w_0 = 0$, and continuity at $z = 0$ with $C(0) = C_0$ forces $b = C_0$; set $H_c = -1/r_-$. The ratio $H_c/H = 2/(\sqrt{1 + 4\,\mathrm{Da}} - 1)$ is strictly decreasing, and the limits follow from $\sqrt{1 + 4\,\mathrm{Da}} - 1 = 2\,\mathrm{Da} + O(\mathrm{Da}^2)$ as $\mathrm{Da} \to 0$ and $(\sqrt{1 + 4\,\mathrm{Da}} - 1)/(2\sqrt{\mathrm{Da}}) \to 1$ as $\mathrm{Da} \to \infty$. Finally $\Phi(z) = K_z n_0 C_0 e^{-z(1/H + 1/H_c)}/H_c$ for $z > 0$, whose right limit is $\Phi(0) = K_z n_0 C_0/H_c$, while $k\int_0^\infty n_0 C_0 e^{-z(1/H + 1/H_c)}\,dz = k n_0 C_0/(1/H + 1/H_c)$, and the two agree because $r = -1/H_c$ solves the characteristic equation: $K_z(1/H_c^2 + 1/(HH_c)) = k$.

The number density of the gas, $n_a C$, decays with the shorter scale $(1/H + 1/H_c)^{-1}$. For small $\mathrm{Da}$ the mixing ratio is nearly uniform over any fixed number of scale heights, though it still decays on the long scale $H_c \approx H/\mathrm{Da}$. The Damköhler number compares the vertical mixing time $H^2/K_z$ with the chemical lifetime $1/k$: with $K_z \approx 10\,\mathrm{m^2\,s^{-1}}$ and $H \approx 7\,\mathrm{km}$, the mixing time is about two months, so gases with lifetimes of years are nearly well mixed in the vertical, while radicals with lifetimes of seconds are not.

## Depends on

- [Hydrostatic isothermal atmosphere and its scale height](../../../atmosphere-and-climate/isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)
- [Atmospheric mixing ratio, column density, and Dobson unit](mixing-ratio-number-density-and-dobson-column-abundance.md)

## Proof depends on

- [Hydrostatic isothermal atmosphere and its scale height](../../../atmosphere-and-climate/isothermal-atmosphere-and-scale-height/isothermal-atmospheric-pressure.md)

## Sources

- G. Brasseur and S. Solomon, Aeronomy of the Middle Atmosphere, 3rd ed., Springer (2005), Section 3.5, [DOI:10.1007/1-4020-3824-0](https://doi.org/10.1007/1-4020-3824-0)
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 4.4; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
