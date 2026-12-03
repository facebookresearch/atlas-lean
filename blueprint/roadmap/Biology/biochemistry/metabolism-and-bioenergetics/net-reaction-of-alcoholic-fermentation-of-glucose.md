# Net reaction of alcoholic fermentation of glucose

Adding the two reactions that turn pyruvate into ethanol to the net reaction of glycolysis gives the conversion of one glucose to two ethanol and two carbon dioxide with a net gain of two ATP. The two NADH formed in glycolysis are used up in making ethanol, so no net NAD⁺ or NADH remains.

**Setting.** As for the [net reaction of glycolysis](net-reaction-of-glycolysis.md): reactants are biochemical reactants at specified pH, reactions are written without hydrogen ions or charge, and NAD⁺ and NADH are two distinct reactants. Carbon dioxide is the molecule $\mathrm{CO_2}$(aq), as on the [gluconeogenesis page](net-reaction-of-gluconeogenesis-from-pyruvate.md). The glycolysis step is that page's net reaction to pyruvate, taken once. The decarboxylase step is written for pyruvate, as the textbook source prints it; the enzyme list prints the general reaction of a 2-oxo carboxylate.

| Step | Enzyme | Reaction | Times |
| --- | --- | --- | --- |
| 1 | glycolysis (ten steps) | glucose $+\ 2\,\mathrm{NAD^+}+2\,\mathrm{ADP}+2\,\mathrm P_{\mathrm i}\to2\,\text{pyruvate}+2\,\mathrm{NADH}+2\,\mathrm{ATP}+2\,\mathrm{H_2O}$ | 1 |
| 2 | pyruvate decarboxylase | pyruvate $\to$ acetaldehyde $+$ carbon dioxide | 2 |
| 3 | alcohol dehydrogenase | acetaldehyde $+$ NADH $\to$ ethanol $+\ \mathrm{NAD^+}$ | 2 |

**Statement.** The sum of the steps with these counts is

$$
\text{glucose}+2\,\mathrm{ADP}+2\,\mathrm P_{\mathrm i}\longrightarrow2\,\text{ethanol}+2\,\text{carbon dioxide}+2\,\mathrm{ATP}+2\,\mathrm{H_2O}.
$$

1. No NAD⁺ or NADH appears in the net reaction: the two NADH formed at step 1 are the two consumed at step 3, and the two NAD⁺ consumed at step 1 are the two formed at step 3.
2. One carbon dioxide and one ethanol are formed per pyruvate, so the amounts of ethanol and carbon dioxide formed are equal. Four of the six carbons of glucose end in ethanol and two in carbon dioxide.
3. All of the ATP in the net reaction comes from step 1: steps 2 and 3 convert no ATP.

## Context

Undergraduate biochemistry and microbiology. The page records the overall stoichiometry of alcoholic fermentation by yeast and similar microorganisms: glycolysis to pyruvate, decarboxylation to acetaldehyde, and reduction of acetaldehyde by NADH to ethanol, which regenerates the NAD⁺ that glycolysis needs. The textbook source states that fermenters make a maximum of two ATP per glucose in glycolysis and that fermentation adds no further ATP. The overall equation and items 1–3 are computed here from the listed steps; they are not quoted from the sources. The page is a count for this reaction scheme, not a yield claimed for a cell: it ignores growth, the glycerol and other side products of real fermentations, and the cost of transport. Lactate as end product is the second boundary on the glycolysis page.

## Depends on

- [Net reaction of glycolysis](net-reaction-of-glycolysis.md)
- [Net reaction of gluconeogenesis from pyruvate](net-reaction-of-gluconeogenesis-from-pyruvate.md)
- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Net reaction of glycolysis](net-reaction-of-glycolysis.md)
- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* The textbook source prints the two reactions of ethanol formation, pyruvate to acetaldehyde and carbon dioxide and acetaldehyde with NADH to ethanol and NAD⁺, and the two-ATP maximum of fermenters. The enzyme list prints the decarboxylase reaction for a 2-oxo carboxylate and the dehydrogenase reaction for a primary alcohol and an aldehyde. The net reaction is the sum of those steps with the glycolysis net reaction; it is not printed by the sources.

*Vector sum.* Write each step as a vector over the named reactants, positive on products. Adding step 1 once and steps 2 and 3 twice each cancels pyruvate (two formed, two used), acetaldehyde (two formed, two used), NADH (two formed, two used) and NAD⁺ (two used, two formed). Carbon dioxide, ethanol, ATP and water remain with the coefficients above. For item 3 the ATP counts of steps 2 and 3 are zero, since neither step has ATP or ADP as a reactant.

*Consistency check.* Each step, and so the net, is balanced in C, N, O, P and S and satisfies $\sum_i\nu_ic_i=0$ with $c=z-N_{\mathrm H}$ for the Mg-free reference species of the glycolysis page and these: acetaldehyde $\mathrm{C_2H_4O}$ ($c=-4$), ethanol $\mathrm{C_2H_6O}$ ($c=-6$) and carbon dioxide $\mathrm{CO_2}$ ($c=0$). For step 2, $c$(pyruvate) $=-4$ gives $0+(-4)-(-4)=0$; for step 3, $-4+(-29)=-33=-6+(-27)$; for the net, $-12-30-6=-48=-12+0-32-4$ on the two sides.

## Sources

- N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster, *Microbiology*, OpenStax, Rice University (2016), Section 8.4 "Fermentation", <https://openstax.org/books/microbiology/pages/8-4-fermentation>: NADH must be reoxidized to NAD⁺ for glycolysis to continue; fermenters produce a maximum of two ATP per glucose during glycolysis and fermentation adds no ATP; alcohol fermentation, Figure 8.17, in which pyruvate decarboxylase removes a carboxyl group from pyruvate, releasing carbon dioxide and giving acetaldehyde, and alcohol dehydrogenase transfers an electron from NADH to acetaldehyde, giving ethanol and NAD⁺.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 4.1.1.1, pyruvate decarboxylase, a 2-oxo carboxylate $=$ an aldehyde $+\ \mathrm{CO_2}$, a thiamine-diphosphate protein (created 1961); EC 1.1.1.1, alcohol dehydrogenase, a primary alcohol $+\ \mathrm{NAD^+}=$ an aldehyde $+$ NADH $+\ \mathrm H^+$.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 8, "Introduction to Metabolism and Glycolysis", Section VII.C, "Reduction to ethanol (microorganisms)".
