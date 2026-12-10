# Net reaction of glycolysis

Adding the ten steps of glycolysis, with the steps after the aldolase cleavage counted twice, gives the net conversion of one glucose to two pyruvate with a net gain of two ATP and two NADH. Adding lactate dehydrogenase cancels the NADH.

**Setting.** Reactants are biochemical reactants at specified pH: each name stands for the equilibrium mixture of its hydrogen-ion species, and reactions are written without hydrogen ions or charge. NAD⁺ and NADH name two distinct reactants, the oxidized and the reduced carrier; the superscript is part of the name. Each listed step, with its count, is a reaction printed by the cited sources.

| Step | Enzyme | Reaction | Count |
| --- | --- | --- | --- |
| 1 | hexokinase or glucokinase | glucose $+$ ATP $\to$ glucose 6-phosphate $+$ ADP | 1 |
| 2 | phosphoglucose isomerase | glucose 6-phosphate $\to$ fructose 6-phosphate | 1 |
| 3 | phosphofructokinase-1 | fructose 6-phosphate $+$ ATP $\to$ fructose 1,6-bisphosphate $+$ ADP | 1 |
| 4 | aldolase | fructose 1,6-bisphosphate $\to$ glyceraldehyde 3-phosphate $+$ dihydroxyacetone phosphate | 1 |
| 5 | triose phosphate isomerase | dihydroxyacetone phosphate $\to$ glyceraldehyde 3-phosphate | 1 |
| 6 | glyceraldehyde-3-phosphate dehydrogenase | glyceraldehyde 3-phosphate $+\ \mathrm{NAD^+}+\mathrm P_{\mathrm i}\to$ 1,3-bisphosphoglycerate $+$ NADH | 2 |
| 7 | phosphoglycerate kinase | 1,3-bisphosphoglycerate $+$ ADP $\to$ 3-phosphoglycerate $+$ ATP | 2 |
| 8 | phosphoglycerate mutase | 3-phosphoglycerate $\to$ 2-phosphoglycerate | 2 |
| 9 | enolase | 2-phosphoglycerate $\to$ phosphoenolpyruvate $+\ \mathrm{H_2O}$ | 2 |
| 10 | pyruvate kinase | phosphoenolpyruvate $+$ ADP $\to$ pyruvate $+$ ATP | 2 |

**Statement.** The sum of the steps with these counts is

$$
\text{glucose}+2\,\mathrm{NAD^+}+2\,\mathrm{ADP}+2\,\mathrm P_{\mathrm i}\longrightarrow2\,\text{pyruvate}+2\,\mathrm{NADH}+2\,\mathrm{ATP}+2\,\mathrm{H_2O}.
$$

1. Two ATP are consumed (steps 1 and 3) and four formed (steps 7 and 10), a net gain of two; two NADH are formed (step 6).
2. *Lactate boundary.* Adding twice the lactate dehydrogenase reaction pyruvate $+$ NADH $\to$ lactate $+\ \mathrm{NAD^+}$ gives

    $$
    \text{glucose}+2\,\mathrm{ADP}+2\,\mathrm P_{\mathrm i}\longrightarrow2\,\text{lactate}+2\,\mathrm{ATP}+2\,\mathrm{H_2O},
    $$

    with no net NAD⁺ or NADH. The two NADH of the net reaction belong to the pyruvate boundary; with lactate as end product the net ATP gain is still two and the carrier is regenerated.

The counts start from free glucose; they are counts of this reaction scheme, not a yield claimed for a cell, whose intermediates also leave the pathway.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* The steps and the net counts (two ATP and two NADH, four ATP formed) are printed by the sources, as is the net equation. Consequence 2 adds the source's lactate dehydrogenase reaction.

*Vector sum.* Write each step as a vector over the named reactants, positive on products. Adding them with their counts cancels every intermediate and gives the net reaction; this sum alone fixes every coefficient, the carrier counts included. Consequence 2 adds two copies of the lactate dehydrogenase vector.

*Consistency check.* Each step, and so the net, is balanced in C, N, O, P and S and satisfies $\sum_i\nu_ic_i=0$ with $c=z-N_{\mathrm H}$ for the Mg-free reference species below, so it is a biochemical reaction at specified pH in the sense of the apparent-constant page. For a Mg-free species $z-N_{\mathrm H}$ equals that page's $z-N_{\mathrm H}-2N_{\mathrm{Mg}}$; magnesium complexes in the same group share the latter, not $z-N_{\mathrm H}$. Element balance alone does not check carrier counts: NAD⁺ and NADH have the same atoms other than hydrogen, and glucose $+\ 3\,\mathrm{NAD^+}+\dots\to\dots+3\,\mathrm{NADH}$ is balanced in C, N, O, P and S but has $\sum_i\nu_ic_i=-2$ and is not the sum of the steps. Reference species: glucose $\mathrm{C_6H_{12}O_6}$ ($c=-12$), glucose 6-phosphate $\mathrm{C_6H_{11}O_9P^{2-}}$ ($c=-13$), fructose 6-phosphate $\mathrm{C_6H_{11}O_9P^{2-}}$ ($c=-13$), fructose 1,6-bisphosphate $\mathrm{C_6H_{10}O_{12}P_2^{4-}}$ ($c=-14$), glyceraldehyde 3-phosphate $\mathrm{C_3H_5O_6P^{2-}}$ ($c=-7$), dihydroxyacetone phosphate $\mathrm{C_3H_5O_6P^{2-}}$ ($c=-7$), 1,3-bisphosphoglycerate $\mathrm{C_3H_4O_{10}P_2^{4-}}$ ($c=-8$), 3-phosphoglycerate $\mathrm{C_3H_4O_7P^{3-}}$ ($c=-7$), 2-phosphoglycerate $\mathrm{C_3H_4O_7P^{3-}}$ ($c=-7$), phosphoenolpyruvate $\mathrm{C_3H_2O_6P^{3-}}$ ($c=-5$), pyruvate $\mathrm{C_3H_3O_3^{-}}$ ($c=-4$), lactate $\mathrm{C_3H_5O_3^{-}}$ ($c=-6$), ATP $\mathrm{C_{10}H_{12}N_5O_{13}P_3^{4-}}$ ($c=-16$), ADP $\mathrm{C_{10}H_{12}N_5O_{10}P_2^{3-}}$ ($c=-15$), phosphate $\mathrm{HO_4P^{2-}}$ ($c=-3$), NAD⁺ $\mathrm{C_{21}H_{26}N_7O_{14}P_2^{-}}$ ($c=-27$), NADH $\mathrm{C_{21}H_{27}N_7O_{14}P_2^{2-}}$ ($c=-29$), water $\mathrm{H_2O}$ ($c=-2$).

## Sources

- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, Rice University (2018), Section 7.2 "Glycolysis", <https://openstax.org/books/biology-2e/pages/7-2-glycolysis>: steps 1–10, the investment of two ATP, and "Outcomes of Glycolysis" (four ATP formed, a net gain of two ATP and two NADH).
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section "The glycolytic pathway": the two stages, the enzymes of each step and the overall reaction; section "Anaerobic utilisation of pyruvate": lactate dehydrogenase regenerates NAD⁺.
- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, Rice University (2022), Section 24.2 "Carbohydrate Metabolism", <https://openstax.org/books/anatomy-and-physiology-2e/pages/24-2-carbohydrate-metabolism>: the glycolysis summary equation and the net yield of two ATP and two NADH.
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.1 "Metabolism - Sugars", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.01%3A_Metabolism_-_Sugars>: pyruvate reduced to lactate by electrons from NADH, producing NAD⁺.
