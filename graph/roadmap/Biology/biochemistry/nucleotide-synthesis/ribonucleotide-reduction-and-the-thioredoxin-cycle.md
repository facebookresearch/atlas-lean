# Ribonucleotide reduction and the thioredoxin cycle

Ribonucleotide reductase turns a ribonucleoside diphosphate into the matching deoxyribonucleoside diphosphate. The reducing power passes through a chain: the enzyme's own pair of thiol groups, then thioredoxin, then thioredoxin reductase, then NADPH.

**Setting.** As for the [net reaction of glycolysis](../metabolism-and-bioenergetics/net-reaction-of-glycolysis.md): biochemical reactants at specified pH, written without hydrogen ions or charge. NDP is a ribonucleoside 5'-diphosphate and dNDP the 2'-deoxyribonucleoside 5'-diphosphate with the same base. $\mathrm{Trx(SH)_2}$ is reduced thioredoxin and $\mathrm{TrxS_2}$ is thioredoxin disulfide. The enzyme's own thiol groups are part of the catalyst and are counted inside step 1. Each step is the reaction printed by the IUBMB enzyme list, read in the direction of synthesis; both are printed there in the reverse direction.

| Step | Enzyme | Reaction |
| --- | --- | --- |
| 1 | ribonucleoside-diphosphate reductase (EC 1.17.4.1) | NDP $+\ \mathrm{Trx(SH)_2}\to$ dNDP $+\ \mathrm{TrxS_2}+\mathrm{H_2O}$ |
| 2 | thioredoxin-disulfide reductase (EC 1.8.1.9) | $\mathrm{TrxS_2}+\mathrm{NADPH}\to\mathrm{Trx(SH)_2}+\mathrm{NADP^+}$ |

**Statement.**

1. Ribonucleoside-diphosphate reductase reduces a ribonucleoside diphosphate to the matching deoxyribonucleoside diphosphate, oxidizing reduced thioredoxin to thioredoxin disulfide (step 1).
2. Thioredoxin-disulfide reductase reduces thioredoxin disulfide back to reduced thioredoxin, oxidizing NADPH to NADP$^+$ (step 2).

## Context

Nucleotide metabolism. The first source describes the same chain: the hydrogen atoms that reduce the 2'-hydroxyl group come from two sulfhydryl groups on the enzyme, which form a disulfide bond; the enzyme is reduced again by thioredoxin; and thioredoxin is reduced again by NADPH through thioredoxin reductase, a selenoprotein. The page covers the thioredoxin-dependent enzyme on diphosphates only. It does not cover the other enzyme classes, the allosteric control of the enzyme, or the reaction mechanism.

## Depends on

None.

## Proof depends on

None.

## Expansion

*Source status.* Both steps are the reactions printed by the IUBMB enzyme list under the cited EC numbers; step 2 drops the hydrogen ion the list writes, as the setting says.

## Sources

- E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer, 2025, Chapter 22, "Nucleotide Metabolism", Section IV.A, "Ribonucleotide reductase": the immediate donors of the hydrogen atoms for the reduction of the 2'-hydroxyl group are two sulfhydryl groups on the enzyme itself (R1 subunit), which form a disulfide bond during the reaction; the source of the reducing equivalents for regenerating the reduced enzyme is thioredoxin; the reducing equivalents for regenerating reduced thioredoxin are provided by NADPH $+\ \mathrm H^+$, in a reaction catalysed by thioredoxin reductase, a selenoprotein.
- Nomenclature Committee of the International Union of Biochemistry and Molecular Biology, *Enzyme Nomenclature*, web edition by G. P. Moss, Queen Mary University of London, <https://iubmb.qmul.ac.uk/enzyme/>: EC 1.17.4.1, ribonucleoside-diphosphate reductase (2'-deoxyribonucleoside 5'-diphosphate $+$ thioredoxin disulfide $+\ \mathrm{H_2O}=$ ribonucleoside 5'-diphosphate $+$ thioredoxin; the disulfide bridge formed in the enzyme is reduced by thioredoxin; created 1972, modified 2017); EC 1.8.1.9, thioredoxin-disulfide reductase (thioredoxin $+\ \mathrm{NADP^+}=$ thioredoxin disulfide $+$ NADPH $+\ \mathrm H^+$; created 1972 as EC 1.6.4.5, transferred 2002).
