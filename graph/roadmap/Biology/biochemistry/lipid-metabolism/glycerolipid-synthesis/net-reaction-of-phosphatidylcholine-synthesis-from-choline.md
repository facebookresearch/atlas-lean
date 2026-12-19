# Net reaction of phosphatidylcholine synthesis from choline

In the CDP-choline (Kennedy) pathway, choline is phosphorylated by ATP, joined to CTP to make CDP-choline, and transferred to diacylglycerol. The sum is choline $+$ ATP $+$ CTP $+$ diacylglycerol $\to$ phosphatidylcholine $+$ ADP $+$ CMP $+\ \mathrm{PP_i}$, a cost of three ATP equivalents; counting the diacylglycerol made from glycerol 3-phosphate and two fatty acids, the cost is seven.

**Setting.** As for the [triacylglycerol page](net-reaction-of-triacylglycerol-synthesis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged; diacylglycerol is 1,2-diacyl-sn-glycerol. Costs are in ATP equivalents ([ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)): other nucleoside triphosphates count as ATP, a triphosphate made into a monophosphate and pyrophosphate counts two, and pyrophosphate hydrolysis counts zero. Each listed step is printed by the IUBMB enzyme list.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | choline kinase (EC 2.7.1.32) | choline $+$ ATP $\to$ phosphocholine $+$ ADP |
| 2 | choline-phosphate cytidylyltransferase (EC 2.7.7.15) | phosphocholine $+$ CTP $\to$ CDP-choline $+\ \mathrm{PP_i}$ |
| 3 | diacylglycerol cholinephosphotransferase (EC 2.7.8.2) | CDP-choline $+$ diacylglycerol $\to$ phosphatidylcholine $+$ CMP |

**Statement.**

1. Steps 1–3 sum to

    $$
    \text{choline}+\mathrm{ATP}+\mathrm{CTP}+\text{diacylglycerol}\longrightarrow\text{phosphatidylcholine}+\mathrm{ADP}+\mathrm{CMP}+\mathrm{PP_i},
    $$

    with phosphocholine and CDP-choline cancelling. The cost is three ATP equivalents: one for ATP made into ADP and two for CTP made into CMP and pyrophosphate.
2. Adding item 3 of the triacylglycerol page, which makes diacylglycerol from glycerol 3-phosphate and two fatty acids for four ATP equivalents, gives

    $$
    \text{glycerol 3-phosphate}+2\,\mathrm{FA}+\text{choline}+3\,\mathrm{ATP}+\mathrm{CTP}+\mathrm{H_2O}\longrightarrow\text{phosphatidylcholine}+2\,\mathrm{AMP}+\mathrm{ADP}+\mathrm{CMP}+3\,\mathrm{PP_i}+\mathrm P_{\mathrm i},
    $$

    a cost of seven ATP equivalents.

The page does not cover other routes to phosphatidylcholine, such as methylation of phosphatidylethanolamine, or the making of choline itself.

## Context

Membrane lipids. The second source describes the Kennedy pathway in the same three steps: choline is phosphorylated by choline kinase to phosphocholine, CDP-choline is formed from phosphocholine and CTP by CTP:phosphocholine cytidylyltransferase, and phosphatidylcholine is formed from CDP-choline and diacylglycerol by an enzyme with cholinephosphotransferase activity. The third source gives the same pathway as the de novo route to phosphatidylcholine. The sums and counts are computed here from the listed steps; they are not quoted from the sources.

## Depends on

- [Net reaction of triacylglycerol synthesis from glycerol 3-phosphate](net-reaction-of-triacylglycerol-synthesis.md)
- [ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)

## Proof depends on

- [Net reaction of triacylglycerol synthesis from glycerol 3-phosphate](net-reaction-of-triacylglycerol-synthesis.md)
- [ATP-equivalent bookkeeping](../../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)

## Expansion

*Item 1.* Step 1 makes phosphocholine, step 2 uses it and makes CDP-choline, and step 3 uses CDP-choline; adding the three leaves the stated net reaction. ATP to ADP counts one and CTP to CMP and pyrophosphate counts two, by the conventions on the ATP-equivalent page, so the cost is $1+2=3$.

*Item 2.* Item 3 of the triacylglycerol page is glycerol 3-phosphate $+\ 2\,\mathrm{FA}+2\,\mathrm{ATP}+\mathrm{H_2O}\to$ diacylglycerol $+\ 2\,\mathrm{AMP}+2\,\mathrm{PP_i}+\mathrm P_{\mathrm i}$, cost four. Adding item 1 cancels diacylglycerol and gives the stated reaction, cost $4+3=7$.

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London: EC 2.7.1.32, choline kinase, ATP $+$ choline $=$ ADP $+$ phosphocholine, <https://iubmb.qmul.ac.uk/enzyme/EC2/7/1/32.html>; EC 2.7.7.15, choline-phosphate cytidylyltransferase, CTP $+$ phosphocholine $=$ diphosphate $+$ CDP-choline, <https://iubmb.qmul.ac.uk/enzyme/EC2/7/7/15.html>; EC 2.7.8.2, diacylglycerol cholinephosphotransferase, CDP-choline $+$ 1,2-diacyl-sn-glycerol $=$ CMP $+$ a phosphatidylcholine, <https://iubmb.qmul.ac.uk/enzyme/EC2/7/8/2.html>.
- J. Korbecki, M. Bosiacki, I. Gutowska, D. Chlubek and I. Baranowska-Bosiacka, *Biosynthesis and significance of fatty acids, glycerophospholipids, and triacylglycerol in the processes of glioblastoma tumorigenesis*, Cancers 15(7) (2023) 2183, <https://doi.org/10.3390/cancers15072183>, Section 3.7.1, "Biosynthesis of phosphatidylcholine": choline phosphorylated by choline kinase to phosphocholine; CDP-choline formed from phosphocholine and CTP by CTP:phosphocholine cytidylyltransferase; phosphatidylcholine formed from CDP-choline and diacylglycerol by an enzyme with cholinephosphotransferase activity.
- J. Korbecki, M. Bosiacki, M. Chlubek, E. Dzięciołowska-Baran, M. Lubkowski, K. Kabacińska and K. Barczak, *Biosynthesis of phosphatidylethanolamine and phosphatidylcholine via the Kennedy pathway in cancer and other pathological conditions*, International Journal of Molecular Sciences 27(17) (2026) 7519, <https://doi.org/10.3390/ijms27177519>, abstract: the de novo biosynthesis of phosphatidylethanolamine and phosphatidylcholine occurs through the Kennedy pathway, in which choline is phosphorylated to phosphocholine and converted by cytidylyltransferases into CDP-choline.
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 17, "Phospholipid, Glycosphingolipid, and Eicosanoid Metabolism", Section III.B, "Phosphatidylcholine and phosphatidylethanolamine".
