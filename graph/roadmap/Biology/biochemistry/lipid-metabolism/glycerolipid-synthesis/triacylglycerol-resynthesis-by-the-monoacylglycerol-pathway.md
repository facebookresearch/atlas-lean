# Triacylglycerol resynthesis by the monoacylglycerol pathway

Dietary triacylglycerol is split in the intestine into 2-monoacylglycerol and two free fatty acids, which intestinal cells take up and join again into triacylglycerol. Rebuilding one triacylglycerol from 2-monoacylglycerol and two fatty acids costs four ATP equivalents, against six from glycerol 3-phosphate and three fatty acids.

**Setting.** As for the [triacylglycerol page](net-reaction-of-triacylglycerol-synthesis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged; FA denotes a long-chain fatty acid and 2-MAG a 2-monoacylglycerol. Costs are in ATP equivalents ([ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)). Step L is the luminal hydrolysis described by the second source, written as one reaction; steps A, M and 4 are printed by the IUBMB enzyme list.

| Step | Enzyme | Reaction | Count |
| --- | --- | --- | --- |
| L | intestinal lipases | triacylglycerol $+\ 2\,\mathrm{H_2O}\to$ 2-MAG $+\ 2$ FA | 1 |
| A | long-chain-fatty-acid–CoA ligase (EC 6.2.1.3) | FA $+$ CoA $+$ ATP $\to$ acyl-CoA $+$ AMP $+\ \mathrm{PP_i}$ | 2 |
| M | 2-acylglycerol O-acyltransferase (EC 2.3.1.22) | acyl-CoA $+$ 2-MAG $\to$ CoA $+$ diacylglycerol | 1 |
| 4 | diacylglycerol O-acyltransferase (EC 2.3.1.20) | acyl-CoA $+$ diacylglycerol $\to$ CoA $+$ triacylglycerol | 1 |

**Statement.**

1. Steps A (twice), M and 4 sum to

    $$
    \text{2-MAG}+2\,\mathrm{FA}+2\,\mathrm{ATP}\longrightarrow\text{triacylglycerol}+2\,\mathrm{AMP}+2\,\mathrm{PP_i},
    $$

    a cost of four ATP equivalents.
2. This is two ATP equivalents less than the six of the glycerol 3-phosphate route in item 1 of the [triacylglycerol page](net-reaction-of-triacylglycerol-synthesis.md), because the monoacylglycerol already carries one acyl group and no phosphate is removed.
3. Adding step L, a dietary triacylglycerol taken apart and rebuilt from the same three acyl groups gives the net reaction $2\,\mathrm{H_2O}+2\,\mathrm{ATP}\to2\,\mathrm{AMP}+2\,\mathrm{PP_i}$, still four ATP equivalents.

The page does not cover how much of the absorbed fat goes by this route, the uptake of the products into cells, or their packaging into chylomicrons.

## Context

Fat absorption. The second source states that dietary triacylglycerol is too hydrophobic to be absorbed intact, that lipases in the small intestine hydrolyze it to free fatty acids and 2-monoacylglycerol, which intestinal cells take up, and that in these cells monoacylglycerol acyltransferase re-esterifies 2-monoacylglycerol to 1,2-diacylglycerol, which diacylglycerol acyltransferase makes into triacylglycerol. The sums and counts are computed here from the listed steps; they are not quoted from the sources.

## Depends on

- [Net reaction of triacylglycerol synthesis from glycerol 3-phosphate](net-reaction-of-triacylglycerol-synthesis.md)
- [ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)

## Proof depends on

- [Net reaction of triacylglycerol synthesis from glycerol 3-phosphate](net-reaction-of-triacylglycerol-synthesis.md)
- [ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)

## Expansion

*Item 1.* Two runs of step A make two acyl-CoA from two FA, two CoA and two ATP, releasing two AMP and two pyrophosphate. Steps M and 4 each use one acyl-CoA and return one CoA; step M makes diacylglycerol from 2-MAG and step 4 uses it. Each ATP made into AMP counts two: $2\cdot2=4$.

*Item 2.* $6-4=2$; the glycerol 3-phosphate route needs a third activation and the phosphatase step.

*Item 3.* Step L turns triacylglycerol and two water into 2-MAG and two FA; item 1 turns these back into triacylglycerol. Triacylglycerol, 2-MAG and the two FA cancel.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London: EC 6.2.1.3, long-chain-fatty-acid–CoA ligase, ATP $+$ a long-chain fatty acid $+$ CoA $=$ AMP $+$ diphosphate $+$ an acyl-CoA, <https://iubmb.qmul.ac.uk/enzyme/EC6/2/1/3.html>; EC 2.3.1.22, 2-acylglycerol O-acyltransferase, acyl-CoA $+$ 2-acylglycerol $=$ CoA $+$ diacylglycerol, <https://iubmb.qmul.ac.uk/enzyme/EC2/3/1/22.html>; EC 2.3.1.20, diacylglycerol O-acyltransferase, acyl-CoA $+$ 1,2-diacyl-sn-glycerol $=$ CoA $+$ triacylglycerol, <https://iubmb.qmul.ac.uk/enzyme/EC2/3/1/20.html>.
- P. J. McFie, A. Patel and S. J. Stone, *The monoacylglycerol acyltransferase pathway contributes to triacylglycerol synthesis in HepG2 cells*, Scientific Reports 12 (2022) 4943, <https://doi.org/10.1038/s41598-022-08946-y>, Introduction: dietary triacylglycerol is too hydrophobic to be absorbed intact; lipases in the small intestine hydrolyze it to free fatty acids and 2-monoacylglycerol, which intestinal epithelial cells take up and use to resynthesize triacylglycerol; MGAT catalyzes the acyl-CoA-dependent re-esterification of 2-monoacylglycerol to 1,2-diacylglycerol, which DGAT enzymes use to make triacylglycerol.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 15, "Dietary Lipid Metabolism", Section II.C, "Degradation by pancreatic enzymes".
