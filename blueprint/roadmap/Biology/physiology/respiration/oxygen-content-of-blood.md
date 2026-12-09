# Oxygen content of blood

For blood with hemoglobin concentration $[\mathrm{Hb}] \ge 0$ (g/dL), oxygen saturation $S_{O_2} \in [0, 1]$ and
oxygen partial pressure $P_{O_2} \ge 0$ (mmHg), the [**oxygen content**](blood-oxygen-content.md) (mL O₂ per dL of blood) is the sum of the
oxygen bound to hemoglobin and the oxygen dissolved in plasma,

$$C_{O_2} = K \, [\mathrm{Hb}] \, S_{O_2} + \alpha \, P_{O_2},$$

where $K > 0$ is the oxygen-binding capacity of hemoglobin (mL O₂ per g of hemoglobin; the cited review uses Hüfner's
constant $1.39$) and $\alpha > 0$ is the solubility coefficient of oxygen in blood ($0.00314$ mL/dL/mmHg at 37 °C in the
cited review). The dissolved term is proportional to the partial pressure, as
[Henry's law](../../../Chemistry/solutions-and-aqueous-equilibria/henry-s-law/README.md) says.

The page defines $C_{O_2}$. At fixed saturation and partial pressure it is affine in $[\mathrm{Hb}] \ge 0$, with slope
$K \, S_{O_2}$ and intercept $\alpha \, P_{O_2}$, so at positive saturation distinct hemoglobin concentrations give
distinct contents: saturation alone does not determine content. This follows from the defining formula; Arora and
Tantia do not state it. With $[\mathrm{Hb}] = 15$ g/dL, $S_{O_2} = 1$ and $P_{O_2} = 100$ mmHg the bound term is
$20.85$ mL/dL, which the cited review rounds to about $20$, and the dissolved term is $0.314$ mL/dL, about $0.3$.
The saturation itself comes from the
[dissociation curve](oxygen-hemoglobin-dissociation-curve.md), which this definition takes as an input rather than
assumes.

## Remarks

Arora and Tantia state this content equation with Hüfner's constant $K = 1.39$ mL O₂ per g of hemoglobin and the
solubility coefficient $\alpha = 0.00314$ mL/dL/mmHg of oxygen at 37 °C; this page allows any $K > 0$ and
$\alpha > 0$.

## Sources

- S. Arora and P. Tantia, "Physiology of oxygen transport and its determinants in intensive care unit", *Indian Journal of Critical Care Medicine* 23(Suppl 3) (2019), S172–S177, <https://doi.org/10.5005/jp-journals-10071-23246>; open-access text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC6785823/>, section "Oxygen Binds to Hemoglobin" under "Transport of Oxygen in Blood — From Alveoli to the Tissues" (content equation with Hüfner's constant $K = 1.39$ mL O₂/g Hb and solubility $\alpha = 0.00314$ mL/dL/mmHg at 37 °C; about $20$ mL/dL bound against $0.3$ mL/dL dissolved at $15$ g/dL, full saturation and $100$ mmHg), with Henry's law for oxygen in blood in "Oxygen Dissolves in Blood" and partial pressure in "Oxygen in the Atmosphere".
- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 22.4, Gas Exchange, "Gas Exchange" (partial pressure; Henry's law for the concentration of a gas in a liquid), <https://openstax.org/books/anatomy-and-physiology-2e/pages/22-4-gas-exchange>.
