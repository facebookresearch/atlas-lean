# Net reaction of gluconeogenesis from pyruvate

Gluconeogenesis from two pyruvate consumes four ATP, two GTP and two NADH per glucose. It is not glycolysis reversed: it replaces the three irreversible glycolytic steps by other reactions and costs six ATP equivalents, four more than the reverse of glycolysis would. From lactate, the reduced-carrier terms cancel.

**Setting.** As for the [net reaction of glycolysis](net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, with NAD⁺ and NADH distinct reactants. Carbon dioxide denotes the molecule $\mathrm{CO_2}$(aq) as a reactant of its own; bicarbonate denotes the reactant whose species are carbonic acid, hydrogen carbonate and carbonate. Compartments are merged, so the transport of oxaloacetate out of the mitochondrion (as malate, reduced by NADH inside and reoxidized outside) contributes no net reaction. Each listed step is printed by the cited sources. Costs are in ATP equivalents as the sources count them ([ATP-equivalent bookkeeping](atp-equivalent-count-of-a-reaction.md)): each ATP or GTP converted to its diphosphate costs one, each formed from its diphosphate gains one.

| Step | Enzyme | Reaction | Count |
| --- | --- | --- | --- |
| 1 | pyruvate carboxylase | pyruvate $+$ bicarbonate $+$ ATP $\to$ oxaloacetate $+$ ADP $+\ \mathrm P_{\mathrm i}$ | 2 |
| 2 | phosphoenolpyruvate carboxykinase | oxaloacetate $+$ GTP $\to$ phosphoenolpyruvate $+$ GDP $+$ carbon dioxide | 2 |
| 2′ | carbonic anhydrase, reversed | carbon dioxide $+\ \mathrm{H_2O}\to$ bicarbonate | 2 |
| 3–6 | glycolytic steps 9, 8, 7, 6 reversed | phosphoenolpyruvate $+\ \mathrm{H_2O}+$ ATP $+$ NADH $\to$ glyceraldehyde 3-phosphate $+$ ADP $+\ \mathrm{NAD^+}+\mathrm P_{\mathrm i}$, in four steps | 2 |
| 7–8 | glycolytic steps 5 and 4 reversed | glyceraldehyde 3-phosphate $\to$ dihydroxyacetone phosphate; the two trioses $\to$ fructose 1,6-bisphosphate | 1 |
| 9 | fructose-1,6-bisphosphatase | fructose 1,6-bisphosphate $+\ \mathrm{H_2O}\to$ fructose 6-phosphate $+\ \mathrm P_{\mathrm i}$ | 1 |
| 10 | phosphoglucose isomerase | fructose 6-phosphate $\to$ glucose 6-phosphate | 1 |
| 11 | glucose-6-phosphatase | glucose 6-phosphate $+\ \mathrm{H_2O}\to$ glucose $+\ \mathrm P_{\mathrm i}$ | 1 |

**Statement.** The sum of the steps with these counts is

$$
2\,\text{pyruvate}+4\,\mathrm{ATP}+2\,\mathrm{GTP}+2\,\mathrm{NADH}+6\,\mathrm{H_2O}\longrightarrow\text{glucose}+4\,\mathrm{ADP}+2\,\mathrm{GDP}+6\,\mathrm P_{\mathrm i}+2\,\mathrm{NAD^+}.
$$

1. The cost is six ATP equivalents. The reverse of the net reaction of glycolysis would cost two; the difference of four is two at the bypass of pyruvate kinase (ATP and GTP per pyruvate, where reversing pyruvate kinase would take one ATP) and two at the bypasses of hexokinase and phosphofructokinase, whose phosphatases release phosphate by hydrolysis instead of returning it to ADP.
2. *Lactate as substrate.* Adding twice lactate $+\ \mathrm{NAD^+}\to$ pyruvate $+$ NADH gives

    $$
    2\,\text{lactate}+4\,\mathrm{ATP}+2\,\mathrm{GTP}+6\,\mathrm{H_2O}\longrightarrow\text{glucose}+4\,\mathrm{ADP}+2\,\mathrm{GDP}+6\,\mathrm P_{\mathrm i},
    $$

    with no net NAD⁺ or NADH: the NADH used at the reversed dehydrogenase step is supplied by the oxidation of lactate.
3. *Cori cycle.* Glucose to two lactate, as on the glycolysis page (a gain of two ATP), followed by consequence 2 (a cost of six) costs four ATP equivalents per glucose.
4. The carbon fixed at step 1 is released at step 2, so no net carbon dioxide or bicarbonate appears.

Some sources write step 1 with carbon dioxide for bicarbonate and without water. In this ledger, where carbon dioxide is the molecule $\mathrm{CO_2}$(aq), that form needs one water to balance.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Net reaction of glycolysis](net-reaction-of-glycolysis.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Net reaction of glycolysis](net-reaction-of-glycolysis.md)

## Expansion

*Source status.* The steps are printed by the sources, which also state that the pathway is not a reversal of glycolysis and that it takes two triphosphates, ATP and GTP, to go from one pyruvate back to one PEP. The net reaction and the counts in consequences 1–4 are the ordinary sum of the listed steps, computed here.

*Vector sum.* Adding the step vectors over named reactants: bicarbonate and carbon dioxide cancel between steps 1, 2 and 2′; water enters twice at step 2′, twice at the reversed enolase step and once each at steps 9 and 11; phosphate leaves twice at step 1, twice at the reversed dehydrogenase step and once each at steps 9 and 11. This sum fixes every coefficient, carrier counts included. Consequence 1 counts $4+2=6$ for the net and $2$ for the reverse of the glycolysis net; consequences 2 and 3 add the lactate dehydrogenase vectors and the glycolysis-to-lactate net.

*Consistency check.* As on the glycolysis page, each step is balanced in C, N, O, P and S and has $\sum_i\nu_ic_i=0$ for the Mg-free reference species there and these: oxaloacetate $\mathrm{C_4H_2O_5^{2-}}$ ($c=-4$), GTP $\mathrm{C_{10}H_{12}N_5O_{14}P_3^{4-}}$ ($c=-16$), GDP $\mathrm{C_{10}H_{12}N_5O_{11}P_2^{3-}}$ ($c=-15$), carbon dioxide $\mathrm{CO_2}$ ($c=0$), bicarbonate $\mathrm{HCO_3^{-}}$ ($c=-2$). The water-free form of step 1 with carbon dioxide fails both checks.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 6.4.1.1, pyruvate carboxylase, ATP $+$ pyruvate $+\ \mathrm{HCO_3^-}=$ ADP $+$ phosphate $+$ oxaloacetate (created 1961); EC 4.1.1.32, phosphoenolpyruvate carboxykinase (GTP), GTP $+$ oxaloacetate $=$ GDP $+$ phosphoenolpyruvate $+\ \mathrm{CO_2}$ (created 1961); EC 4.2.1.1, carbonic anhydrase, $\mathrm{H_2CO_3}=\mathrm{CO_2}+\mathrm{H_2O}$ (created 1961, modified 2016).
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>, section "Gluconeogenesis": that gluconeogenesis is not simply a reversal of glycolysis, the fructose-1,6-bisphosphatase, isomerase and glucose-6-phosphatase reactions, and the malate route out of the mitochondrion; section "The glycolytic pathway" for the steps run in reverse.
- K. Ahern, I. Rajagopal and T. Tan, *Biochemistry Free For All*, Oregon State University, LibreTexts edition, Section 6.1 "Metabolism - Sugars", <https://bio.libretexts.org/Bookshelves/Biochemistry/Book%3A_Biochemistry_Free_For_All_(Ahern_Rajagopal_and_Tan)/06%3A_Metabolism/6.01%3A_Metabolism_-_Sugars>: paragraphs on pyruvate kinase (two enzymes, two reactions and two triphosphates, ATP and GTP, from one pyruvate back to one PEP), lactate as a gluconeogenic source, and the Cori cycle (lactate reoxidized to pyruvate in the liver by lactate dehydrogenase).
- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, Rice University (2022), Section 24.2, subsection "Gluconeogenesis", <https://openstax.org/books/anatomy-and-physiology-2e/pages/24-2-carbohydrate-metabolism>: gluconeogenesis is not simply the reverse of glycolysis; hexokinase is replaced by glucose-6-phosphatase and phosphofructokinase-1 by fructose-1,6-bisphosphatase.
