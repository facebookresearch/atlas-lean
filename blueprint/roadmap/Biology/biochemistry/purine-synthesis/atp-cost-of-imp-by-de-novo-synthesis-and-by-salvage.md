# ATP cost of IMP by de novo synthesis and by salvage

Inosine monophosphate (IMP), the first purine nucleotide, can be built on ribose 5-phosphate in eleven enzyme steps, or made in two steps by attaching ribose phosphate to free hypoxanthine. The de novo sum is ribose 5-phosphate $+\ 5$ ATP $+\ 2$ glutamine $+$ glycine $+$ aspartate $+\ \mathrm{CO_2}+2$ 10-formyltetrahydrofolate $+\ \mathrm{H_2O}\to$ IMP $+$ AMP $+\ \mathrm{PP_i}+4$ ADP $+\ 4\,\mathrm P_{\mathrm i}+2$ glutamate $+$ fumarate $+\ 2$ tetrahydrofolate, a cost of six ATP equivalents. The salvage sum costs two.

**Setting.** As for the [net reaction of glycolysis](../metabolism-and-bioenergetics/net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged. PRPP is 5-phospho-α-D-ribose 1-diphosphate and fTHF is 10-formyltetrahydrofolate. Costs are in ATP equivalents ([ATP-equivalent bookkeeping](../metabolism-and-bioenergetics/atp-equivalent-count-of-a-reaction.md)): ATP made into ADP costs one, ATP made into AMP and pyrophosphate costs two, and pyrophosphate hydrolysis counts zero. Each step is printed by the IUBMB enzyme list; steps 1, 6 and 10 are printed there in the reverse direction and are used here in the direction of IMP synthesis. The IUBMB entry for step 6 notes that it is the reaction that occurs in vertebrates; *Escherichia coli* uses two enzymes instead. Intermediates are abbreviated: PRA (5-phospho-D-ribosylamine), GAR and FGAR (the glycinamide ribonucleotide and its formyl form), FGAM (the formylglycinamidine), AIR (5-aminoimidazole ribonucleotide), CAIR (its 4-carboxylate), SAICAR (the succinocarboxamide), AICAR (the 4-carboxamide) and FAICAR (the 5-formamido 4-carboxamide).

| Step | Enzyme | Reaction | Count |
| --- | --- | --- | --- |
| P | ribose-phosphate diphosphokinase (EC 2.7.6.1) | ribose 5-phosphate $+$ ATP $\to$ PRPP $+$ AMP | 2 |
| 1 | amidophosphoribosyltransferase (EC 2.4.2.14) | PRPP $+$ glutamine $+\ \mathrm{H_2O}\to$ PRA $+\ \mathrm{PP_i}+$ glutamate | 0 |
| 2 | phosphoribosylamine–glycine ligase (EC 6.3.4.13) | PRA $+$ glycine $+$ ATP $\to$ GAR $+$ ADP $+\ \mathrm P_{\mathrm i}$ | 1 |
| 3 | phosphoribosylglycinamide formyltransferase (EC 2.1.2.2) | GAR $+$ fTHF $\to$ FGAR $+$ tetrahydrofolate | 0 |
| 4 | phosphoribosylformylglycinamidine synthase (EC 6.3.5.3) | FGAR $+$ glutamine $+$ ATP $+\ \mathrm{H_2O}\to$ FGAM $+$ glutamate $+$ ADP $+\ \mathrm P_{\mathrm i}$ | 1 |
| 5 | phosphoribosylformylglycinamidine cyclo-ligase (EC 6.3.3.1) | FGAM $+$ ATP $\to$ AIR $+$ ADP $+\ \mathrm P_{\mathrm i}$ | 1 |
| 6 | phosphoribosylaminoimidazole carboxylase (EC 4.1.1.21) | AIR $+\ \mathrm{CO_2}\to$ CAIR | 0 |
| 7 | phosphoribosylaminoimidazolesuccinocarboxamide synthase (EC 6.3.2.6) | CAIR $+$ aspartate $+$ ATP $\to$ SAICAR $+$ ADP $+\ \mathrm P_{\mathrm i}$ | 1 |
| 8 | adenylosuccinate lyase (EC 4.3.2.2) | SAICAR $\to$ AICAR $+$ fumarate | 0 |
| 9 | phosphoribosylaminoimidazolecarboxamide formyltransferase (EC 2.1.2.3) | AICAR $+$ fTHF $\to$ FAICAR $+$ tetrahydrofolate | 0 |
| 10 | IMP cyclohydrolase (EC 3.5.4.10) | FAICAR $\to$ IMP $+\ \mathrm{H_2O}$ | 0 |
| S | hypoxanthine phosphoribosyltransferase (EC 2.4.2.8) | hypoxanthine $+$ PRPP $\to$ IMP $+\ \mathrm{PP_i}$ | 0 |

**Statement.**

1. Steps P and 1–10 sum to

    $$
    \begin{aligned}
    &\text{ribose 5-phosphate}+5\,\mathrm{ATP}+2\,\text{Gln}+\text{Gly}+\text{Asp}+\mathrm{CO_2}+2\,\mathrm{fTHF}+\mathrm{H_2O}\\
    &\quad\longrightarrow\mathrm{IMP}+\mathrm{AMP}+\mathrm{PP_i}+4\,\mathrm{ADP}+4\,\mathrm P_{\mathrm i}+2\,\text{Glu}+\text{fumarate}+2\,\mathrm{THF},
    \end{aligned}
    $$

    with PRPP and the ten intermediates cancelling. Five ATP are used and the cost is six ATP equivalents.
2. Steps P and S sum to ribose 5-phosphate $+$ hypoxanthine $+$ ATP $\to$ IMP $+$ AMP $+\ \mathrm{PP_i}$, a cost of two ATP equivalents.
3. Salvage of hypoxanthine therefore saves four ATP equivalents per IMP, together with two glutamine, one glycine, one aspartate, one $\mathrm{CO_2}$ and two one-carbon units carried by fTHF.

The page does not cover the conversion of IMP to AMP and GMP, regulation, the cost of making ribose 5-phosphate, glutamine or the one-carbon units, or salvage of guanine and adenine.

## Context

Purine nucleotide supply. The second source states that de novo purine synthesis takes ten sequential reactions catalysed by six enzymes to form IMP and that it requires five ATP molecules per IMP; item 1 also uses five ATP molecules, one in step P and four in steps 2, 4, 5 and 7. The third source names the six enzymes that convert PRPP into IMP in ten steps, and states that PRPP is made from ATP and ribose 5-phosphate with release of AMP, that PRPP is the only phosphoribosyl donor in both the de novo and the salvage pathways, and that hypoxanthine-guanine phosphoribosyltransferase salvages hypoxanthine and guanine to IMP and GMP by a PRPP-dependent transfer. The sums and counts are computed here from the listed steps.

## Depends on

- [ATP-equivalent bookkeeping](../metabolism-and-bioenergetics/atp-equivalent-count-of-a-reaction.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [ATP-equivalent bookkeeping](../metabolism-and-bioenergetics/atp-equivalent-count-of-a-reaction.md)

## Expansion

*Item 1.* Step P makes PRPP, which step 1 uses. Each intermediate is made by one step and used by the next: PRA (1→2), GAR (2→3), FGAR (3→4), FGAM (4→5), AIR (5→6), CAIR (6→7), SAICAR (7→8), AICAR (8→9) and FAICAR (9→10). What is left on the left side is ribose 5-phosphate, one ATP from step P and one each from steps 2, 4, 5 and 7, glutamine from steps 1 and 4, glycine from step 2, fTHF from steps 3 and 9, $\mathrm{CO_2}$ from step 6, aspartate from step 7, and water from steps 1 and 4. Step 10 returns one water, so one water is used net. The right side keeps IMP, AMP from step P, pyrophosphate from step 1, ADP and phosphate from steps 2, 4, 5 and 7, glutamate from steps 1 and 4, tetrahydrofolate from steps 3 and 9, and fumarate from step 8. The cost is $2+4\cdot1=6$.

*Items 2 and 3.* Step S uses the PRPP from step P, so the sum is as stated, with cost 2. Subtracting, $6-2=4$, and the co-substrates listed in item 3 are the ones in item 1 that do not appear in item 2.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London: EC 2.7.6.1, ribose-phosphate diphosphokinase, ATP $+$ D-ribose 5-phosphate $=$ AMP $+$ 5-phospho-α-D-ribose 1-diphosphate, <https://iubmb.qmul.ac.uk/enzyme/EC2/7/6/1.html>; EC 2.4.2.14, amidophosphoribosyltransferase, 5-phospho-β-D-ribosylamine $+$ diphosphate $+$ L-glutamate $=$ L-glutamine $+$ 5-phospho-α-D-ribose 1-diphosphate $+\ \mathrm{H_2O}$, <https://iubmb.qmul.ac.uk/enzyme/EC2/4/2/14.html>; EC 6.3.4.13, phosphoribosylamine–glycine ligase, <https://iubmb.qmul.ac.uk/enzyme/EC6/3/4/13.html>; EC 2.1.2.2, phosphoribosylglycinamide formyltransferase 1, <https://iubmb.qmul.ac.uk/enzyme/EC2/1/2/2.html>; EC 6.3.5.3, phosphoribosylformylglycinamidine synthase, <https://iubmb.qmul.ac.uk/enzyme/EC6/3/5/3.html>; EC 6.3.3.1, phosphoribosylformylglycinamidine cyclo-ligase, <https://iubmb.qmul.ac.uk/enzyme/EC6/3/3/1.html>; EC 4.1.1.21, phosphoribosylaminoimidazole carboxylase, 5-amino-1-(5-phospho-D-ribosyl)imidazole-4-carboxylate $=$ 5-amino-1-(5-phospho-D-ribosyl)imidazole $+\ \mathrm{CO_2}$, <https://iubmb.qmul.ac.uk/enzyme/EC4/1/1/21.html>; EC 6.3.2.6, phosphoribosylaminoimidazolesuccinocarboxamide synthase, <https://iubmb.qmul.ac.uk/enzyme/EC6/3/2/6.html>; EC 4.3.2.2, adenylosuccinate lyase, reaction (2), <https://iubmb.qmul.ac.uk/enzyme/EC4/3/2/2.html>; EC 2.1.2.3, phosphoribosylaminoimidazolecarboxamide formyltransferase, <https://iubmb.qmul.ac.uk/enzyme/EC2/1/2/3.html>; EC 3.5.4.10, IMP cyclohydrolase, IMP $+\ \mathrm{H_2O}=$ 5-formamido-1-(5-phospho-D-ribosyl)imidazole-4-carboxamide, <https://iubmb.qmul.ac.uk/enzyme/EC3/5/4/10.html>; EC 2.4.2.8, hypoxanthine phosphoribosyltransferase, IMP $+$ diphosphate $=$ hypoxanthine $+$ 5-phospho-α-D-ribose 1-diphosphate, <https://iubmb.qmul.ac.uk/enzyme/EC2/4/2/8.html>.
- R. C. Mazzarino, *Targeting future pandemics, a case for de novo purine synthesis and basic research*, Front. Immunol. 12 (2021) 694300, <https://doi.org/10.3389/fimmu.2021.694300>, Figure 1B and the surrounding text (ten sequential reactions catalysed by six enzymes to form IMP; five ATP molecules per IMP synthesized).
- M. Camici, M. Garcia-Gil, S. Allegrini, R. Pesi, G. Bernardini, V. Micheli and M. G. Tozzi, *Inborn errors of purine salvage and catabolism*, Metabolites 13(7) (2023) 787, <https://doi.org/10.3390/metabo13070787>, sections on phosphoribosylpyrophosphate synthetase and hypoxanthine-guanine phosphoribosyltransferase, and the caption of Figure 2 (six enzymes catalysing the ten steps from PRPP to IMP).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 22, "Nucleotide Metabolism".
