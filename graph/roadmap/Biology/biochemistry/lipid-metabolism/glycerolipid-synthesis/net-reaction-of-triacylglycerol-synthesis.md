# Net reaction of triacylglycerol synthesis from glycerol 3-phosphate

Making one triacylglycerol from glycerol 3-phosphate and three fatty acids takes three activations to acyl-CoA, three acyl transfers and one phosphate removal. The sum is glycerol 3-phosphate $+\ 3$ fatty acids $+\ 3$ ATP $+\ \mathrm{H_2O}\to$ triacylglycerol $+\ 3$ AMP $+\ 3\,\mathrm{PP_i}+\mathrm P_{\mathrm i}$, a cost of six ATP equivalents, or seven when glycerol 3-phosphate is made from glycerol by glycerol kinase.

**Setting.** As for the [net reaction of glycolysis](../../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged. FA denotes a long-chain fatty acid and acyl-CoA its thioester; the three fatty acids may differ, and the count does not depend on which goes to which position. Costs are in ATP equivalents ([ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)): ATP converted to AMP and pyrophosphate costs two, and pyrophosphate hydrolysis counts zero. Each listed step is printed by the IUBMB enzyme list.

| Step | Enzyme | Reaction | Count |
| --- | --- | --- | --- |
| A | long-chain-fatty-acid–CoA ligase (EC 6.2.1.3) | FA $+$ CoA $+$ ATP $\to$ acyl-CoA $+$ AMP $+\ \mathrm{PP_i}$ | 3 |
| 1 | glycerol-3-phosphate 1-O-acyltransferase (EC 2.3.1.15) | acyl-CoA $+$ sn-glycerol 3-phosphate $\to$ CoA $+$ 1-acyl-sn-glycerol 3-phosphate | 1 |
| 2 | 1-acylglycerol-3-phosphate O-acyltransferase (EC 2.3.1.51) | acyl-CoA $+$ 1-acyl-sn-glycerol 3-phosphate $\to$ CoA $+$ phosphatidate | 1 |
| 3 | phosphatidate phosphatase (EC 3.1.3.4) | phosphatidate $+\ \mathrm{H_2O}\to$ 1,2-diacyl-sn-glycerol $+\ \mathrm P_{\mathrm i}$ | 1 |
| 4 | diacylglycerol O-acyltransferase (EC 2.3.1.20) | acyl-CoA $+$ 1,2-diacyl-sn-glycerol $\to$ CoA $+$ triacylglycerol | 1 |
| G | glycerol kinase (EC 2.7.1.30) | glycerol $+$ ATP $\to$ sn-glycerol 3-phosphate $+$ ADP | 0 or 1 |

**Statement.**

1. Steps A (three times) and 1–4 sum to

    $$
    \text{glycerol 3-phosphate}+3\,\mathrm{FA}+3\,\mathrm{ATP}+\mathrm{H_2O}\longrightarrow\text{triacylglycerol}+3\,\mathrm{AMP}+3\,\mathrm{PP_i}+\mathrm P_{\mathrm i},
    $$

    with CoA, the three acyl-CoA, 1-acylglycerol 3-phosphate, phosphatidate and diacylglycerol cancelling. The cost is six ATP equivalents.
2. Starting from glycerol, step G adds one ATP made into ADP, so the cost is seven ATP equivalents.
3. Stopping after step 3 gives glycerol 3-phosphate $+\ 2\,\mathrm{FA}+2\,\mathrm{ATP}+\mathrm{H_2O}\to$ diacylglycerol $+\ 2\,\mathrm{AMP}+2\,\mathrm{PP_i}+\mathrm P_{\mathrm i}$, a cost of four ATP equivalents.

The page does not cover the dihydroxyacetone phosphate route, the monoacylglycerol route of the intestine, or where in the cell each step happens.

## Context

Lipid storage. The second source describes the same sequence: acyl transfer from acyl-CoA to the sn-1 position of glycerol 3-phosphate by glycerol-3-phosphate acyltransferases, conversion of phosphatidic acid to diacylglycerol by enzymes with phosphatidate phosphatase activity, and transfer of an acyl group to diacylglycerol by diacylglycerol acyltransferases to make triacylglycerol. Item 3 is the diacylglycerol that the [phosphatidylcholine page](net-reaction-of-phosphatidylcholine-synthesis-from-choline.md) starts from. The sums and counts are computed here from the listed steps; they are not quoted from the sources.

## Depends on

- [ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)
- [Balanced reaction for a composition matrix](../../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)

## Expansion

*Item 1.* Three runs of step A give three acyl-CoA, consuming three FA, three CoA and three ATP and releasing three AMP and three pyrophosphate. Steps 1, 2 and 4 each use one acyl-CoA and release one CoA, so the three CoA come back. Step 1 makes 1-acylglycerol 3-phosphate, step 2 uses it and makes phosphatidate, step 3 uses phosphatidate and water and makes diacylglycerol and phosphate, and step 4 uses diacylglycerol. What is left is the stated net reaction. Each ATP made into AMP counts two, so the cost is $3\cdot2=6$.

*Items 2 and 3.* Step G makes glycerol 3-phosphate from glycerol and one ATP made into ADP, which counts one: $6+1=7$. Leaving out step 4 and one run of step A leaves two acyl transfers and two activations, $2\cdot2=4$.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London: EC 6.2.1.3, long-chain-fatty-acid–CoA ligase, ATP $+$ a long-chain fatty acid $+$ CoA $=$ AMP $+$ diphosphate $+$ an acyl-CoA, <https://iubmb.qmul.ac.uk/enzyme/EC6/2/1/3.html>; EC 2.3.1.15, glycerol-3-phosphate 1-O-acyltransferase, acyl-CoA $+$ sn-glycerol 3-phosphate $=$ CoA $+$ 1-acyl-sn-glycerol 3-phosphate, <https://iubmb.qmul.ac.uk/enzyme/EC2/3/1/15.html>; EC 2.3.1.51, 1-acylglycerol-3-phosphate O-acyltransferase, acyl-CoA $+$ 1-acyl-sn-glycerol 3-phosphate $=$ CoA $+$ 1,2-diacyl-sn-glycerol 3-phosphate, <https://iubmb.qmul.ac.uk/enzyme/EC2/3/1/51.html>; EC 3.1.3.4, phosphatidate phosphatase, a 1,2-diacylglycerol 3-phosphate $+\ \mathrm{H_2O}=$ a 1,2-diacyl-sn-glycerol $+$ phosphate, <https://iubmb.qmul.ac.uk/enzyme/EC3/1/3/4.html>; EC 2.3.1.20, diacylglycerol O-acyltransferase, acyl-CoA $+$ 1,2-diacyl-sn-glycerol $=$ CoA $+$ triacylglycerol, <https://iubmb.qmul.ac.uk/enzyme/EC2/3/1/20.html>; EC 2.7.1.30, glycerol kinase, ATP $+$ glycerol $=$ ADP $+$ sn-glycerol 3-phosphate, <https://iubmb.qmul.ac.uk/enzyme/EC2/7/1/30.html>.
- J. Korbecki, M. Bosiacki, I. Gutowska, D. Chlubek and I. Baranowska-Bosiacka, *Biosynthesis and significance of fatty acids, glycerophospholipids, and triacylglycerol in the processes of glioblastoma tumorigenesis*, Cancers 15(7) (2023) 2183, <https://doi.org/10.3390/cancers15072183>, Sections 3.1.1 (acyl transfer from acyl-CoA to the sn-1 position of glycerol 3-phosphate by GPATs), 3.4 (phosphatidic acid converted to diacylglycerol by enzymes with phosphatidate phosphatase activity) and the section on DGAT (transfer of an acyl residue to diacylglycerol).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 16, "Fatty Acid, Triacylglycerol, and Ketone Body Metabolism", Section III.G, "Storage as triacylglycerol components".
