# Net reaction of the citric acid cycle per acetyl-CoA and per glucose

One turn of the citric acid cycle oxidizes the acetyl group of one acetyl-CoA to two carbon dioxide, reducing three NAD⁺ and one FAD and forming one GTP, with oxaloacetate regenerated. With pyruvate dehydrogenase, one pyruvate gives three carbon dioxide and four NADH; per glucose, all counts after glycolysis double.

**Setting.** As for the [net reaction of glycolysis](net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged. NAD⁺ and NADH, and FAD and FADH₂, are distinct reactants; FAD/FADH₂ at succinate dehydrogenase is the enzyme-bound flavin, treated as a reactant pair. Carbon dioxide denotes the molecule $\mathrm{CO_2}$(aq). No cycle intermediate is withdrawn or added during the turn. Each listed step is printed by the cited sources.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 0 | pyruvate dehydrogenase complex | pyruvate $+$ CoA $+\ \mathrm{NAD^+}\to$ acetyl-CoA $+$ carbon dioxide $+$ NADH |
| 1 | citrate synthase | acetyl-CoA $+$ oxaloacetate $+\ \mathrm{H_2O}\to$ citrate $+$ CoA |
| 2 | aconitase | citrate $\to$ isocitrate |
| 3 | isocitrate dehydrogenase | isocitrate $+\ \mathrm{NAD^+}\to$ α-ketoglutarate $+$ carbon dioxide $+$ NADH |
| 4 | α-ketoglutarate dehydrogenase | α-ketoglutarate $+$ CoA $+\ \mathrm{NAD^+}\to$ succinyl-CoA $+$ carbon dioxide $+$ NADH |
| 5 | succinyl-CoA synthetase (GDP-forming) | succinyl-CoA $+$ GDP $+\ \mathrm P_{\mathrm i}\to$ succinate $+$ GTP $+$ CoA |
| 6 | succinate dehydrogenase | succinate $+$ FAD $\to$ fumarate $+\ \mathrm{FADH_2}$ |
| 7 | fumarase | fumarate $+\ \mathrm{H_2O}\to$ malate |
| 8 | malate dehydrogenase | malate $+\ \mathrm{NAD^+}\to$ oxaloacetate $+$ NADH |

**Statement.** Steps 1–8 sum to

$$
\text{acetyl-CoA}+3\,\mathrm{NAD^+}+\mathrm{FAD}+\mathrm{GDP}+\mathrm P_{\mathrm i}+2\,\mathrm{H_2O}\longrightarrow2\,\mathrm{CO_2}+3\,\mathrm{NADH}+\mathrm{FADH_2}+\mathrm{GTP}+\text{CoA}.
$$

1. *Per pyruvate*, adding step 0: pyruvate $+\ 4\,\mathrm{NAD^+}+\mathrm{FAD}+\mathrm{GDP}+\mathrm P_{\mathrm i}+2\,\mathrm{H_2O}\to3\,\mathrm{CO_2}+4\,\mathrm{NADH}+\mathrm{FADH_2}+\mathrm{GTP}$; CoA cancels.
2. *Per glucose*, adding the [net reaction of glycolysis](net-reaction-of-glycolysis.md) to twice consequence 1:

    $$
    \text{glucose}+10\,\mathrm{NAD^+}+2\,\mathrm{FAD}+2\,\mathrm{ADP}+2\,\mathrm{GDP}+4\,\mathrm P_{\mathrm i}+2\,\mathrm{H_2O}\longrightarrow6\,\mathrm{CO_2}+10\,\mathrm{NADH}+2\,\mathrm{FADH_2}+2\,\mathrm{ATP}+2\,\mathrm{GTP}.
    $$

    Of the ten NADH, two are formed in glycolysis and eight by pyruvate dehydrogenase and the cycle.
3. Oxaloacetate does not appear in the net reaction: the cycle consumes and regenerates it. The two carbon dioxide released in one turn need not carry the carbons of the acetyl group that entered in that turn; the statement counts amounts, not labeled atoms.
4. Where step 5 is catalyzed by the ADP-forming isoform, ADP and ATP replace GDP and GTP; one nucleoside triphosphate per turn either way.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Net reaction of glycolysis](net-reaction-of-glycolysis.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)
- [Net reaction of glycolysis](net-reaction-of-glycolysis.md)

## Expansion

*Source status.* The steps are printed by the sources, which also give the counts: per acetyl group two carbon dioxide, three NADH, one FADH₂ and one GTP or ATP; per pyruvate one more carbon dioxide and NADH at pyruvate dehydrogenase; per glucose these doubled, with two ATP and two NADH from glycolysis. The net equations are the ordinary sums of the listed steps, computed here.

*Vector sum.* Citrate, isocitrate, α-ketoglutarate, succinyl-CoA, succinate, fumarate, malate and oxaloacetate cancel; the sum fixes every coefficient, carrier counts included. Consequences 1 and 2 add step 0 and the glycolysis net.

*Consistency check.* Each step is balanced in C, N, O, P and S and has $\sum_i\nu_ic_i=0$ for the Mg-free reference species (pyruvate, NAD⁺, NADH, phosphate and water as on the glycolysis page, GDP and GTP as on the gluconeogenesis page): CoA $\mathrm{C_{21}H_{32}N_7O_{16}P_3S^{4-}}$ ($c=-36$), acetyl-CoA $\mathrm{C_{23}H_{34}N_7O_{17}P_3S^{4-}}$ ($c=-38$), citrate $\mathrm{C_6H_5O_7^{3-}}$ ($c=-8$), isocitrate $\mathrm{C_6H_5O_7^{3-}}$ ($c=-8$), α-ketoglutarate $\mathrm{C_5H_4O_5^{2-}}$ ($c=-6$), succinyl-CoA $\mathrm{C_{25}H_{35}N_7O_{19}P_3S^{5-}}$ ($c=-40$), succinate $\mathrm{C_4H_4O_4^{2-}}$ ($c=-6$), fumarate $\mathrm{C_4H_2O_4^{2-}}$ ($c=-4$), malate $\mathrm{C_4H_4O_5^{2-}}$ ($c=-6$), oxaloacetate $\mathrm{C_4H_2O_5^{2-}}$ ($c=-4$), FAD $\mathrm{C_{27}H_{31}N_9O_{15}P_2^{2-}}$ ($c=-33$), FADH₂ $\mathrm{C_{27}H_{33}N_9O_{15}P_2^{2-}}$ ($c=-35$), carbon dioxide $\mathrm{CO_2}$ ($c=0$). Element balance alone cannot check the carrier counts, since FAD and FADH₂ have the same atoms other than hydrogen.

## Sources

- M. A. Clark, M. Douglas and J. Choi, *Biology 2e*, OpenStax, Rice University (2018), Section 7.3 "Oxidation of Pyruvate and the Citric Acid Cycle", <https://openstax.org/books/biology-2e/pages/7-3-oxidation-of-pyruvate-and-the-citric-acid-cycle>: pyruvate to acetyl-CoA with one carbon dioxide and one NADH; steps 1–8; three NADH, one FADH₂ and one ATP or GTP per turn depending on the isoenzyme; that the carbon dioxide of a turn need not contain the most recently added carbons.
- A. Judge and M. S. Dodd, *Metabolism*, Essays in Biochemistry 64 (2020) 607–647, <https://doi.org/10.1042/EBC20190041>: the pyruvate dehydrogenase reaction (section "Aerobic fate of pyruvate"), the succinyl-CoA synthetase reaction and the TCA cycle steps, and the balance sheet for glucose.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 6.2.1.4, succinate—CoA ligase (GDP-forming), GTP $+$ succinate $+$ CoA $=$ GDP $+$ phosphate $+$ succinyl-CoA; EC 6.2.1.5, succinate—CoA ligase (ADP-forming), the same with ATP and ADP (both created 1961).
