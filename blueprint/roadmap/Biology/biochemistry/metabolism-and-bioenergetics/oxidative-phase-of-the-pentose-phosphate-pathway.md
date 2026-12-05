# Oxidative phase of the pentose phosphate pathway

The three oxidative steps of the pentose phosphate pathway convert one glucose 6-phosphate to ribulose 5-phosphate and carbon dioxide and reduce two NADP⁺, with no ATP.

**Setting.** As for the [net reaction of glycolysis](net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge. NADP⁺ and NADPH are distinct reactants, and distinct from NAD⁺ and NADH. Carbon dioxide denotes the molecule $\mathrm{CO_2}$(aq). Each listed step is printed by the cited source.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | glucose-6-phosphate dehydrogenase | glucose 6-phosphate $+\ \mathrm{NADP^+}\to$ 6-phosphoglucono-δ-lactone $+$ NADPH |
| 2 | 6-phosphogluconolactonase | 6-phosphoglucono-δ-lactone $+\ \mathrm{H_2O}\to$ 6-phosphogluconate |
| 3 | 6-phosphogluconate dehydrogenase | 6-phosphogluconate $+\ \mathrm{NADP^+}\to$ ribulose 5-phosphate $+$ NADPH $+$ carbon dioxide |

**Statement.** The sum of the three steps is

$$
\text{glucose 6-phosphate}+2\,\mathrm{NADP^+}+\mathrm{H_2O}\longrightarrow\text{ribulose 5-phosphate}+2\,\mathrm{NADPH}+\mathrm{CO_2}.
$$

Per glucose 6-phosphate this gives two NADPH and one carbon dioxide, from the only decarboxylation of the pathway at step 3, and involves no nucleoside phosphate, NAD⁺ or NADH. Glucose from outside the cell first costs one ATP at hexokinase, which is outside this boundary.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* The three steps are printed by Ahern; Judge and Dodd state that the oxidative phase converts glucose 6-phosphate to ribulose 5-phosphate and generates NADPH. The net equation is the ordinary sum of the steps, computed here.

*Vector sum.* The lactone and 6-phosphogluconate cancel; the sum fixes every coefficient, including the two NADPH.

*Consistency check.* Each step is balanced in C, N, O, P and S and has $\sum_i\nu_ic_i=0$ for the Mg-free reference species (glucose 6-phosphate and water as on the glycolysis page): NADP⁺ $\mathrm{C_{21}H_{25}N_7O_{17}P_3^{3-}}$ ($c=-28$), NADPH $\mathrm{C_{21}H_{26}N_7O_{17}P_3^{4-}}$ ($c=-30$), 6-phosphoglucono-δ-lactone $\mathrm{C_6H_9O_9P^{2-}}$ ($c=-11$), 6-phosphogluconate $\mathrm{C_6H_{10}O_{10}P^{3-}}$ ($c=-13$), ribulose 5-phosphate $\mathrm{C_5H_9O_8P^{2-}}$ ($c=-11$), carbon dioxide $\mathrm{CO_2}$ ($c=0$).

## Sources

- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.1 "Metabolism - Sugars", pentose phosphate pathway subsections "Oxidation #1", "Hydrolysis" and "Decarboxylation", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.01%3A_Metabolism_-_Sugars>: the three reactions and enzymes, and that reaction 3 is the only decarboxylation in the pathway and the last oxidative step.
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section "PPP" and Figure 10: the oxidative phase converts glucose 6-phosphate into ribulose 5-phosphate and generates NADPH.
