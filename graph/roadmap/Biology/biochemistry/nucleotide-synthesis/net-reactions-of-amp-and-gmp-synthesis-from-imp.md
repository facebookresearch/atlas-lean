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

Nucleotide metabolism. The first source states that the conversion of IMP to AMP or GMP is a two-step pathway that needs energy and nitrogen, with GTP and aspartate for AMP and ATP and glutamine for GMP; items 1 and 2 list their steps as the enzyme list prints them. Item 3 restates which triphosphate each branch uses, as the source gives it; the page claims nothing about how the cell regulates the two branches.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Source status.* Every step is the reaction printed by the IUBMB enzyme list under the cited EC number. Step G1 drops the hydrogen ion the list writes, as the setting says; step G2 is the overall reaction the list prints, which it also splits into glutamine hydrolysis and the amination of XMP by the ammonia this releases.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 22, "Nucleotide Metabolism", Section III.E, "Adenosine and guanosine monophosphate synthesis": the conversion of IMP to either AMP or GMP uses a two-step, energy- and nitrogen-requiring pathway; AMP synthesis requires GTP as an energy source and aspartate as a nitrogen source, whereas GMP synthesis requires ATP and glutamine.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 6.3.4.4, adenylosuccinate synthase (GTP $+$ IMP $+$ L-aspartate $=$ GDP $+$ phosphate $+\ N^6$-(1,2-dicarboxyethyl)-AMP; created 1961); EC 4.3.2.2, adenylosuccinate lyase ($N^6$-(1,2-dicarboxyethyl)AMP $=$ fumarate $+$ AMP; created 1961, modified 2000); EC 1.1.1.205, IMP dehydrogenase (IMP $+\ \mathrm{NAD^+}+\mathrm{H_2O}=$ XMP $+$ NADH $+\ \mathrm H^+$; created 1961 as EC 1.2.1.14, transferred 1984); EC 6.3.5.2, GMP synthase (glutamine-hydrolysing) (ATP $+$ XMP $+$ L-glutamine $+\ \mathrm{H_2O}=$ AMP $+$ diphosphate $+$ GMP $+$ L-glutamate, overall reaction; created 1961, modified 2013).
