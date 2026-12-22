# Net reaction of squalene synthesis from acetyl-CoA

Making one squalene, the 30-carbon precursor of cholesterol, from acetyl-CoA takes 18 acetyl-CoA and 18 ATP: six mevalonate units are made, each costs three ATP on its way to isopentenyl diphosphate, and six carbons leave as carbon dioxide.

**Setting.** As for the [net reaction of glycolysis](../bioenergetics-and-carbohydrate-metabolism/net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge, compartments merged. NADP⁺ and NADPH are the oxidized and reduced carriers; NAD(P)H means NADH or NADPH, as the enzyme list allows for squalene synthase, and NAD(P)⁺ its oxidized form. The supply of acetyl-CoA, the regeneration of the reduced carriers, pyrophosphate hydrolysis and the steps from squalene to cholesterol are outside the boundary. Costs are in ATP equivalents ([ATP-equivalent bookkeeping](../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)). Each step is the reaction printed by the IUBMB enzyme list, read in the direction of the pathway; the count is how many times it runs per squalene.

| Step | Enzyme | Reaction | Count |
| --- | --- | --- | --- |
| 1 | acetyl-CoA C-acetyltransferase (EC 2.3.1.9) | 2 acetyl-CoA $\to$ CoA $+$ acetoacetyl-CoA | 6 |
| 2 | hydroxymethylglutaryl-CoA synthase (EC 2.3.3.10) | acetyl-CoA $+\ \mathrm{H_2O}+$ acetoacetyl-CoA $\to$ HMG-CoA $+$ CoA | 6 |
| 3 | hydroxymethylglutaryl-CoA reductase (NADPH) (EC 1.1.1.34) | HMG-CoA $+\ 2\,\mathrm{NADPH}\to$ mevalonate $+$ CoA $+\ 2\,\mathrm{NADP^+}$ | 6 |
| 4 | mevalonate kinase (EC 2.7.1.36) | ATP $+$ mevalonate $\to$ ADP $+$ 5-phosphomevalonate | 6 |
| 5 | phosphomevalonate kinase (EC 2.7.4.2) | ATP $+$ 5-phosphomevalonate $\to$ ADP $+$ 5-diphosphomevalonate | 6 |
| 6 | diphosphomevalonate decarboxylase (EC 4.1.1.33) | ATP $+$ 5-diphosphomevalonate $\to$ ADP $+\ \mathrm P_{\mathrm i}+$ IPP $+\ \mathrm{CO_2}$ | 6 |
| 7 | isopentenyl-diphosphate Δ-isomerase (EC 5.3.3.2) | IPP $\to$ DMAPP | 2 |
| 8 | dimethylallyltranstransferase (EC 2.5.1.1) | DMAPP $+$ IPP $\to$ geranyl diphosphate $+\ \mathrm{PP_i}$ | 2 |
| 9 | (2E,6E)-farnesyl diphosphate synthase (EC 2.5.1.10) | geranyl diphosphate $+$ IPP $\to$ farnesyl diphosphate $+\ \mathrm{PP_i}$ | 2 |
| 10 | squalene synthase (EC 2.5.1.21) | 2 farnesyl diphosphate $+$ NAD(P)H $\to$ squalene $+\ 2\,\mathrm{PP_i}+$ NAD(P)⁺ | 1 |

Here HMG-CoA is (S)-3-hydroxy-3-methylglutaryl-CoA, mevalonate is (R)-mevalonate, IPP is isopentenyl diphosphate and DMAPP is dimethylallyl diphosphate. For EC 5.3.3.2 these are synonyms of the names the IUBMB list prints, 3-methylbut-3-en-1-yl diphosphate and prenyl diphosphate.

**Statement.** The sum of steps 1–10, each taken its count of times, is

$$
18\,\text{acetyl-CoA}+6\,\mathrm{H_2O}+18\,\mathrm{ATP}+12\,\mathrm{NADPH}+\mathrm{NAD(P)H}\longrightarrow\text{squalene}+18\,\mathrm{CoA}+18\,\mathrm{ADP}+6\,\mathrm P_{\mathrm i}+6\,\mathrm{PP_i}+6\,\mathrm{CO_2}+12\,\mathrm{NADP^+}+\mathrm{NAD(P)^+}.
$$

1. Each mevalonate uses three ATP, at steps 4, 5 and 6, all converted to ADP, so turning one mevalonate into IPP costs three ATP equivalents. Six IPP are used per squalene (two at step 7, two at step 8, two at step 9), so the cost is $6\cdot3=18$ ATP equivalents. Pyrophosphate hydrolysis costs nothing, so the count is 18 with or without it in the boundary.
2. Carbon: the 36 carbons of 18 acetyl groups become the 30 carbons of squalene and 6 carbon dioxide, one from each mevalonate at step 6.
3. Reduction uses 13 reduced carriers: 12 NADPH at step 3 (two per mevalonate) and one NAD(P)H at step 10.

## Context

Undergraduate biochemistry. The source counts squalene as six isoprenoid units and states the total of 18 ATP of item 1. The later steps from squalene to cholesterol are not counted here.

## Depends on

- [ATP-equivalent bookkeeping](../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)
- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [ATP-equivalent bookkeeping](../bioenergetics-and-carbohydrate-metabolism/atp-equivalent-count-of-a-reaction.md)
- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* Every step is the reaction printed by the IUBMB enzyme list under the cited EC number; step 3 is printed there in the reverse direction to the one used here, and steps 1 and 10 are the overall reactions the list prints. The sum is the ordinary sum of the listed steps, computed here.

*Vector sum.* Acetoacetyl-CoA, HMG-CoA, mevalonate, 5-phosphomevalonate, 5-diphosphomevalonate, IPP, DMAPP, geranyl diphosphate and farnesyl diphosphate are each formed as often as they are used and cancel. Acetyl-CoA: $6\cdot2+6=18$. CoA: $6+6+6=18$. ATP and ADP: $6\cdot3=18$. Pyrophosphate: $2+2+2=6$. The counts are fixed by needing one squalene: two farnesyl diphosphate, so two each of steps 7–9 and six IPP in all, so six of steps 1–6.

*Consistency check.* Each step balances in C, N, O, P and S with the reference formulas of the listed species (hydrogen and charge are not tracked, as on the glycolysis page).

## Sources

- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.3.1.9 (2 acetyl-CoA $=$ CoA $+$ acetoacetyl-CoA); EC 2.3.3.10 (acetyl-CoA $+\ \mathrm{H_2O}+$ acetoacetyl-CoA $=$ (S)-3-hydroxy-3-methylglutaryl-CoA $+$ CoA); EC 1.1.1.34 ((R)-mevalonate $+$ CoA $+\ 2\,\mathrm{NADP^+}=$ (S)-3-hydroxy-3-methylglutaryl-CoA $+\ 2\,\mathrm{NADPH}+2\,\mathrm H^+$); EC 2.7.1.36 (ATP $+$ (R)-mevalonate $=$ ADP $+$ (R)-5-phosphomevalonate); EC 2.7.4.2 (ATP $+$ (R)-5-phosphomevalonate $=$ ADP $+$ (R)-5-diphosphomevalonate); EC 4.1.1.33 (ATP $+$ (R)-5-diphosphomevalonate $=$ ADP $+$ phosphate $+$ isopentenyl diphosphate $+\ \mathrm{CO_2}$); EC 5.3.3.2 (3-methylbut-3-en-1-yl diphosphate $=$ prenyl diphosphate); EC 2.5.1.1 (dimethylallyl diphosphate $+$ isopentenyl diphosphate $=$ diphosphate $+$ geranyl diphosphate); EC 2.5.1.10 (geranyl diphosphate $+$ isopentenyl diphosphate $=$ diphosphate $+$ (2E,6E)-farnesyl diphosphate); EC 2.5.1.21 (2 (2E,6E)-farnesyl diphosphate $+$ NAD(P)H $+\ \mathrm H^+=$ squalene $+$ 2 diphosphate $+$ NAD(P)$^+$).
- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 18, "Cholesterol, Lipoprotein, and Steroid Metabolism", Section III.C, "Cholesterol synthesis from mevalonate": mevalonate is converted to 5-pyrophosphomevalonate in two steps, each transferring a phosphate from ATP; the decarboxylation to IPP requires ATP; squalene is formed from six isoprenoid units, and since 3 ATP are hydrolyzed per mevalonate converted to IPP, a total of 18 ATP are required to make squalene.
