# Bulk and shear moduli from Young's modulus and Poisson's ratio

For an isotropic linear elastic solid with Young's modulus $Y$ and Poisson's ratio $\sigma$ in the range $-1 < \sigma < 1/2$, the bulk modulus is $Y/(3(1 - 2\sigma))$, the shear modulus is $Y/(2(1 + \sigma))$, and the modulus for uniaxial strain is $(1 - \sigma)Y/((1 + \sigma)(1 - 2\sigma))$.

Let $Y > 0$ and $-1 < \sigma < 1/2$. Consider small strains of an isotropic linear elastic solid obeying, for a stress with principal values $S_1, S_2, S_3$ (tension positive), the generalized Hooke's law along the principal axes

$$\epsilon_1 = \frac{1}{Y}\big(S_1 - \sigma(S_2 + S_3)\big), \quad \epsilon_2 = \frac{1}{Y}\big(S_2 - \sigma(S_3 + S_1)\big), \quad \epsilon_3 = \frac{1}{Y}\big(S_3 - \sigma(S_1 + S_2)\big),$$

with the principal axes of strain equal to those of stress. Then:

1. (Bulk modulus.) Under every hydrostatic stress $S_1 = S_2 = S_3 = -P$, $P \in \mathbb R$, the volume strain is $\epsilon_1 + \epsilon_2 + \epsilon_3 = -P/K$ with

    $$K = \frac{Y}{3(1 - 2\sigma)} > 0 .$$

2. (Shear modulus.) Under every pure shear stress $g \in \mathbb R$ (components $S_{xy} = S_{yx} = g$, all others zero, whose principal stresses are $g$, $-g$, $0$ along axes at $45°$), the shear angle $\theta = 2\epsilon_{xy}$ satisfies $g = \mu\theta$ with

    $$\mu = \frac{Y}{2(1 + \sigma)} > 0 .$$

3. (Uniaxial strain.) If $\epsilon_2 = \epsilon_3 = 0$, then $S_2 = S_3 = \frac{\sigma}{1 - \sigma}S_1$ and

    $$S_1 = \frac{(1 - \sigma)\,Y}{(1 + \sigma)(1 - 2\sigma)}\,\epsilon_1 .$$

Conversely, $Y = 9K\mu/(3K + \mu)$ and $\sigma = (3K - 2\mu)/(2(3K + \mu))$, and every pair $K > 0$, $\mu > 0$ arises from exactly one pair $Y > 0$, $-1 < \sigma < 1/2$. At the ends of the range the law degenerates: $\sigma = 1/2$ is incompressible ($K$ unbounded), $\sigma = -1$ has unbounded $\mu$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 sums the three equations, giving $-3P(1 - 2\sigma)/Y$. Part 2 applies Hooke's law in the principal axes of the pure shear, where the principal strains are $\pm(1 + \sigma)g/Y$, and rotates back: the off-diagonal strain is $(1 + \sigma)g/Y$ and the shear angle is twice it. For part 3, subtracting the second and third equations gives $(1 + \sigma)(S_2 - S_3) = 0$, so $S_2 = S_3$; the second equation then reads $(1 - \sigma)S_2 = \sigma S_1$, and $1 - \sigma > 0$ in the range; substitute into the first. The inversion is algebra, and $3K + \mu > 0$. In terms of $K$ and $\mu$ the elastic energy density is $\frac K2(\operatorname{tr}\epsilon)^2 + \mu|\operatorname{dev}\epsilon|^2$, positive for nonzero strain when $K, \mu > 0$ (see [the isotropic elastic energy of a nonzero small strain is positive](elastic-energy-pos.md)).

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 38-1 and Section 38-2, Eqs. (38.6)–(38.20); free online edition, California Institute of Technology, [Chapter 38](https://www.feynmanlectures.caltech.edu/II_38.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 39-2; free online edition, California Institute of Technology, [Chapter 39](https://www.feynmanlectures.caltech.edu/II_39.html).
