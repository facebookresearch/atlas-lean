# Net reaction of dTMP synthesis with folate regeneration

Thymidylate synthase makes dTMP from dUMP by adding a methyl group taken from 5,10-methylenetetrahydrofolate, which it leaves as dihydrofolate. Dihydrofolate reductase, using NADPH, and serine hydroxymethyltransferase, using serine, turn the folate back into 5,10-methylenetetrahydrofolate. Over the full cycle the folate cancels, and the net reaction is dUMP, serine and NADPH to dTMP, glycine and NADP+.

**Setting.** As for the [net reaction of glycolysis](../net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge. THF is 5,6,7,8-tetrahydrofolate, $\mathrm{CH_2\text{-}THF}$ is 5,10-methylenetetrahydrofolate and DHF is 7,8-dihydrofolate. The source of dUMP and the fates of the products are outside the boundary. Each step is the reaction printed by the IUBMB enzyme list, read in the direction of the cycle; steps 2 and 3 are printed there in the reverse direction.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | thymidylate synthase (EC 2.1.1.45) | dUMP $+\ \mathrm{CH_2\text{-}THF}\to$ dTMP $+$ DHF |
| 2 | dihydrofolate reductase (EC 1.5.1.3) | DHF $+$ NADPH $\to$ THF $+\ \mathrm{NADP^+}$ |
| 3 | glycine hydroxymethyltransferase, also called serine hydroxymethyltransferase (EC 2.1.2.1) | THF $+$ serine $\to\ \mathrm{CH_2\text{-}THF}+$ glycine $+\ \mathrm{H_2O}$ |

**Statement.**

1. The sum of steps 1–3 is
$$\mathrm{dUMP}+\text{serine}+\mathrm{NADPH}\longrightarrow\mathrm{dTMP}+\text{glycine}+\mathrm{NADP^+}+\mathrm{H_2O}.$$
2. The folate carrier is a conserved moiety of the cycle: THF, $\mathrm{CH_2\text{-}THF}$ and DHF are each made once and used once, and none appears in the net reaction.
3. Step 1 alone, $\mathrm{dUMP}+\mathrm{CH_2\text{-}THF}\to\mathrm{dTMP}+\mathrm{DHF}$, turns one methylene tetrahydrofolate into one dihydrofolate. If step 2 is blocked, each dTMP made uses up one reduced folate that the cycle cannot return.

## Context

Undergraduate biochemistry. The source notes that this reaction is unusual because the folate gives both a one-carbon unit and two hydrogen atoms from its pteridine ring, so it leaves as dihydrofolate, and that dihydrofolate reductase, which turns it back into tetrahydrofolate, is inhibited by folate analogs such as methotrexate. Item 3 is the bookkeeping behind that: without step 2, the reduced folate is used up one molecule per dTMP. The page states nothing about rates, drug doses or other folate pathways.

## Depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Proof depends on

- [Apparent equilibrium constant and transformed reaction Gibbs energy](../../../../Chemistry/chemical-thermodynamics/biochemical-transformed-thermodynamics/apparent-equilibrium-constant.md)
- [Balanced reaction for a composition matrix](../../../../Chemistry/amounts-and-stoichiometry/balanced-reactions-and-stoichiometric-conservati/is-balanced.md)

## Expansion

*Source status.* Every step is the reaction printed by the IUBMB enzyme list under the cited EC number; step 2 drops the hydrogen ion the list writes, as the setting says. The net reaction is the ordinary sum of the listed steps, computed here.

*Vector sum.* $\mathrm{CH_2\text{-}THF}$ is used in step 1 and made in step 3; DHF is made in step 1 and used in step 2; THF is made in step 2 and used in step 3. Each cancels, which gives items 1 and 2. Item 3 reads the coefficients of step 1.

*Consistency check.* Each step balances in C, N, O, P and S with the reference formulas of the listed species (hydrogen and charge are not tracked, as on the glycolysis page).

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 22, "Nucleotide Metabolism", Section VI.E, "Deoxythymidine monophosphate synthesis": dUMP is converted to dTMP by thymidylate synthase, which uses $N^5,N^{10}$-methylene-THF as the source of the methyl group; THF contributes not only a one-carbon unit but also two hydrogen atoms from the pteridine ring, which oxidizes THF to DHF; DHF can be reduced back to THF by DHF reductase, an enzyme inhibited by folate analogs such as methotrexate.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 2.1.1.45, thymidylate synthase (5,10-methylenetetrahydrofolate $+$ dUMP $=$ dihydrofolate $+$ dTMP; created 1976); EC 1.5.1.3, dihydrofolate reductase (5,6,7,8-tetrahydrofolate $+\ \mathrm{NADP^+}=$ 7,8-dihydrofolate $+$ NADPH $+\ \mathrm H^+$; created 1961, modified 1976); EC 2.1.2.1, glycine hydroxymethyltransferase, other name serine hydroxymethyltransferase (5,10-methylenetetrahydrofolate $+$ glycine $+\ \mathrm{H_2O}=$ tetrahydrofolate $+$ L-serine; created 1961, modified 1983).
