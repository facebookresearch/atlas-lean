# Unscreened perimeter length and acinus Péclet number

For oxygen crossing the alveolar membrane, let $D_{O_2,air} > 0$ be the diffusivity of oxygen in air, $\beta > 0$ its
solubility in water as a dimensionless partition coefficient (molecules per unit volume of water per molecule per
unit volume of gas), $D_{O_2,water} > 0$ its diffusivity in the membrane and $\tau > 0$ the membrane thickness (positivity is a
page restriction). The **membrane permeability** and the **unscreened perimeter length** are

$$W_{O_2} = \frac{\beta\, D_{O_2,water}}{\tau}, \qquad \Lambda = \frac{D_{O_2,air}}{W_{O_2}} = \frac{D_{O_2,air}\, \tau}{\beta\, D_{O_2,water}} .$$

For an airway generation $Z$ of a branched airway tree whose last generation is $Z_{max} \ge Z$, with mean air velocity
$U(Z) \ge 0$ at generation $Z$ and mean acinar duct length $\lambda > 0$, the **acinus Péclet number** is

$$P_a = \frac{U(Z)\, (Z_{max} - Z)\, \lambda}{D_{O_2,air}} ,$$

which compares the air velocity with the mean diffusion velocity needed to reach the end of the alveolar sacs, at
distance of order $(Z_{max} - Z)\lambda$.

## Remarks

Background from the source, not part of the definition.

The source places the transition from convective to diffusive oxygen transport at
the generation where $P_a = 1$.

In the source, $\Lambda$ enters the boundary condition of a diffusion problem for the oxygen concentration in the acinar
air space, whose conductance and efficiency it computes numerically; that diffusion problem is not stated here.

## Depends on

## Proof depends on

## Sources

- B. Sapoval, M. Filoche and E. R. Weibel, "Smaller is better—but not too small: A physical scale for the design of the mammalian pulmonary acinus", *Proceedings of the National Academy of Sciences* 99(16) (2002), 10411–10416, <https://doi.org/10.1073/pnas.122352499>; published version (PubMed Central <https://pmc.ncbi.nlm.nih.gov/articles/PMC124928/>), section "The Phenomenon of Diffusion Screening in Acinar Airways" (the permeability "$W_{O_2} = \beta \times D_{O_2,water}/\tau$"; the unnumbered display defining $\Lambda$, after "we derive a parameter that has the dimension of a length"; and the solubility "$1.41$ nmol⋅cm$^{-3}$⋅torr$^{-1}$ … or $2.4 \cdot 10^{-2}$ molecule per unit volume of water for one molecule per unit gas volume") and section "The Acinus Peclet Number and the Allometric Behavior of the Metabolic Rates" (the unnumbered display after "The 'acinus Peclet number' $P_a$ is then defined as", the distance $(Z_{max} - Z)\lambda$, and "the convection–diffusion transition ($P_a = 1$)"). The source's results on acinus efficiency, its estimates of $\Lambda$ and of the transition generations at rest and in exercise are numerical and are not stated here.
