# AMP and GMP synthesis from IMP

Inosine monophosphate (IMP) is the branch point of purine synthesis. Making AMP from it uses one GTP and takes its new nitrogen from aspartate, releasing fumarate; making GMP uses one ATP, cleaved to AMP and pyrophosphate, takes its new nitrogen from glutamine, and is an oxidation by NAD+.

**Setting.** As for the [net reaction of glycolysis](../metabolism-and-bioenergetics/net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge. The source of IMP and the fates of the products are outside the boundary. Each step is the reaction printed by the IUBMB enzyme list, read in the direction of the pathway; adenylosuccinate is $N^6$-(1,2-dicarboxyethyl)-AMP and XMP is xanthosine 5'-phosphate.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| A1 | adenylosuccinate synthase (EC 6.3.4.4) | IMP $+$ aspartate $+$ GTP $\to$ adenylosuccinate $+$ GDP $+\ \mathrm P_{\mathrm i}$ |
| A2 | adenylosuccinate lyase (EC 4.3.2.2) | adenylosuccinate $\to$ AMP $+$ fumarate |
| G1 | IMP dehydrogenase (EC 1.1.1.205) | IMP $+\ \mathrm{NAD^+}+\mathrm{H_2O}\to$ XMP $+$ NADH |
| G2 | GMP synthase (glutamine-hydrolysing) (EC 6.3.5.2) | XMP $+$ ATP $+$ glutamine $+\ \mathrm{H_2O}\to$ GMP $+$ AMP $+\ \mathrm{PP_i}+$ glutamate |

**Statement.**

1. AMP is made from IMP by steps A1 and A2: adenylosuccinate synthase joins aspartate to IMP using GTP, which it leaves as GDP and phosphate, and adenylosuccinate lyase splits adenylosuccinate into AMP and fumarate.
2. GMP is made from IMP by steps G1 and G2: IMP dehydrogenase oxidizes IMP to XMP with NAD$^+$, and GMP synthase (glutamine-hydrolysing) aminates XMP to GMP using ATP, which it cleaves to AMP and pyrophosphate, and glutamine, which it leaves as glutamate.
3. Each branch spends the triphosphate of the other purine: the AMP branch uses GTP (step A1) and the GMP branch uses ATP (step G2).

## Context

Nucleotide metabolism. Every step is the reaction printed by the IUBMB enzyme list under the cited EC number; step G1 omits the proton per the setting, and step G2 is the overall reaction printed by the list (which also splits it into glutamine hydrolysis and XMP amination). The first source outlines the two-step purine branches from IMP (GTP and aspartate for AMP; ATP and glutamine for GMP). The page claims nothing about how the cell regulates the two branches.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 22, "Nucleotide Metabolism", Section III.E: overview of the two-step pathways from IMP to AMP (using GTP and aspartate) and to GMP (using ATP and glutamine).
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 6.3.4.4, adenylosuccinate synthase (GTP $+$ IMP $+$ L-aspartate $=$ GDP $+$ phosphate $+\ N^6$-(1,2-dicarboxyethyl)-AMP; created 1961); EC 4.3.2.2, adenylosuccinate lyase ($N^6$-(1,2-dicarboxyethyl)AMP $=$ fumarate $+$ AMP; created 1961, modified 2000); EC 1.1.1.205, IMP dehydrogenase (IMP $+\ \mathrm{NAD^+}+\mathrm{H_2O}=$ XMP $+$ NADH $+\ \mathrm H^+$; created 1961 as EC 1.2.1.14, transferred 1984); EC 6.3.5.2, GMP synthase (glutamine-hydrolysing) (ATP $+$ XMP $+$ L-glutamine $+\ \mathrm{H_2O}=$ AMP $+$ diphosphate $+$ GMP $+$ L-glutamate, overall reaction; created 1961, modified 2013).
